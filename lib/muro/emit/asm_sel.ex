defmodule Muro.Emit.AsmSel do
  @moduledoc """
  Register-allocated Cortex-M0 image for the zero-heap protocol fragment.

  Layouts and the calling convention are `Muro.Emit.AsmProto`'s. A live
  word is a virtual register; `Muro.Emit.AsmAlloc` places it in `r0`–`r6`,
  `r12`, or `r8`–`r11`, and spills the rest. A composite parameter stays
  where it arrived: register words are saved, and a stack word is loaded
  at the use. A spilled stack word keeps the incoming offset as its home.
  A word already in an outgoing slot is not stored again when the
  callee is a function this image lowers, or a register-only helper.
  Any other call stores the word again. A composite
  result is written through the hidden pointer. A call copies one
  outgoing stack word at a time. A jump inside the function is a plain
  `b` while the whole function fits the narrow branch range. Past that,
  the jump is a `bl`.
  """

  import Bitwise

  alias Muro.Emit.{AsmAlloc, AsmBcat, AsmProto, AsmScope, NatPrim}
  alias Muro.IR.Rep

  @doc """
  The text blocks of the allocated protocol image, or
  `{:error, "asm:scope: run NAME: REASON"}`. `names` maps each run to its label.
  """
  def compile(book, funs, names, opts \\ [])
      when is_list(book) and is_list(funs) and is_map(names) and is_list(opts) do
    reps = Rep.of_book(book)
    heap? = Keyword.get_lazy(opts, :heap?, fn -> AsmProto.needs_heap?(funs, reps) end)
    cpu = Keyword.get(opts, :cpu, :cortex_m0)
    fpu? = Muro.Emit.Asm.fpu?(cpu)

    ctx = %{
      reps: reps,
      names: names,
      sigs: %{},
      faults: %{},
      book: book,
      heap?: heap?,
      cpu: cpu,
      fpu?: fpu?
    }

    {ctx, first} = AsmProto.bind_sigs(funs, ctx)

    if first do
      {:error, first}
    else
      try do
        {texts, used, rod, nullary} =
          Enum.reduce(Enum.with_index(funs), {[], MapSet.new(), [], []}, fn {fun, i},
                                                                            {acc, used, rod,
                                                                             nullary} ->
            {text, used, rod, nullary} =
              try do
                compile_fun(fun, ctx, i, used, rod, nullary)
              catch
                kind, reason ->
                  case AsmScope.scope_throw(kind, reason) do
                    {:ok, thrown} -> throw({:asm_named, fun.name, thrown})
                    :no -> :erlang.raise(kind, reason, __STACKTRACE__)
                  end
              end

            {acc ++ [text], used, rod, nullary}
          end)

        {:ok, texts ++ AsmProto.fragment(used, rod, nullary)}
      catch
        {:asm_named, name, thrown} ->
          {:error, AsmScope.line(name, AsmScope.reason(thrown))}

        {:nat_range, msg} ->
          {:error, msg}
      end
    end
  end

  @doc false
  # Same answer as `Muro.Emit.AsmProto.fun_status/2`, for this lowering.
  def fun_status(fun, ctx) when is_map(fun) and is_map(ctx) do
    if Map.has_key?(ctx.sigs, fun.name) do
      try do
        _ = compile_fun(fun, ctx, 0, MapSet.new(), [], [])
        :ok
      catch
        {:scope, {:call, name}} when is_binary(name) ->
          {:ref, name}

        :scope ->
          {:error, AsmScope.line(fun.name, AsmScope.reason(:scope))}

        {:scope, thrown} ->
          {:error, AsmScope.line(fun.name, AsmScope.reason(thrown))}

        {:nat_range, msg} ->
          {:error, msg}
      end
    else
      detail = ctx |> Map.get(:faults, %{}) |> Map.get(fun.name, AsmScope.reason(:scope))
      {:error, AsmScope.line(fun.name, detail)}
    end
  end

  defp compile_fun(fun, ctx, i, used, rod, nullary) do
    sig = sig!(%{ctx: ctx}, fun.name)

    case sig.buf do
      :wrap ->
        {wrap_text, used, rod, nullary} =
          compile_buf_wrapper(fun, sig, ctx, ".Lp#{i}w_", used, rod, nullary)

        {inner_text, used, rod, nullary} =
          compile_fun_body(
            fun,
            sig,
            :ptr,
            sig.buf_label,
            false,
            nil,
            ctx,
            ".Lp#{i}_",
            used,
            rod,
            nullary
          )

        {wrap_text <> "\n\n" <> inner_text, used, rod, nullary}

      :slice ->
        note = AsmBcat.buffer_comment(fun.name, ctx.bcat)
        name = Map.fetch!(ctx.names, fun.name)

        compile_fun_body(
          fun,
          sig,
          :slice,
          name,
          fun.export,
          note,
          ctx,
          ".Lp#{i}_",
          used,
          rod,
          nullary
        )

      :ptr ->
        compile_fun_body(
          fun,
          sig,
          :ptr,
          sig.buf_label,
          false,
          nil,
          ctx,
          ".Lp#{i}_",
          used,
          rod,
          nullary
        )

      :none ->
        name = Map.fetch!(ctx.names, fun.name)

        compile_fun_body(
          fun,
          sig,
          :none,
          name,
          fun.export,
          nil,
          ctx,
          ".Lp#{i}_",
          used,
          rod,
          nullary
        )
    end
  end

  defp compile_buf_wrapper(fun, sig, ctx, prefix, used, rod, nullary) do
    st = new_st(ctx, prefix, used, rod, nullary, sig.buf_stack)
    {vp, st} = fresh(st)
    st = push(st, {:bind, vp, {:reg, 0}})
    {vcap, st} = fresh(st)
    st = push(st, {:bind, vcap, {:reg, 1}})
    {param_vals, st} = bind_param_vals(sig.params, sig.locs, st)

    {cur_id, st} = alloc_mem(st, 2, 4)
    st = push(st, {:mstr, vp, cur_id, 0})
    st = push(st, {:mstr, vcap, cur_id, 1})
    {cur_v, st} = fresh(st)
    st = push(st, {:madr, cur_v, cur_id, 0})
    st = %{st | cur: cur_v}

    {[r0_v, r1_v], st} = fresh_n(2, st)
    st = emit_call_vals(fun.name, param_vals, nil, [r0_v, r1_v], st)
    st = push(st, {:ret, [{r0_v, 0}, {r1_v, 1}]})

    name = Map.fetch!(ctx.names, fun.name)
    note = AsmBcat.buffer_comment(fun.name, ctx.bcat)
    lower_st(st, name, true, note, prefix, sig.buf_stack, ctx)
  end

  defp compile_fun_body(fun, sig, buf_mode, name, export?, note, ctx, prefix, used, rod, nullary) do
    body = AsmProto.machine_term(fun, ctx)
    out = out_area(body, ctx)
    plocs = if buf_mode == :ptr, do: sig.buf_locs, else: sig.locs
    st = new_st(ctx, prefix, used, rod, nullary, out)

    {rp, st} =
      if sig.hidden do
        {v, st} = fresh(st)
        {v, push(st, {:bind, v, {:reg, 0}})}
      else
        {nil, st}
      end

    {cur_entry, st} =
      case buf_mode do
        :none ->
          {:none, st}

        :slice ->
          {vp, st} = fresh(st)
          st = push(st, {:bind, vp, {:reg, 0}})
          {vcap, st} = fresh(st)
          st = push(st, {:bind, vcap, {:reg, 1}})
          {{:slice, vp, vcap}, st}

        :ptr ->
          {cv, st} = fresh(st)
          st = push(st, {:bind, cv, {:reg, if(sig.hidden, do: 1, else: 0)}})
          {{:ptr, cv}, st}
      end

    {param_vals, st} = bind_param_vals(sig.params, plocs, st)

    {cur_v, st} =
      case cur_entry do
        :none ->
          {nil, st}

        {:ptr, cv} ->
          {cv, st}

        {:slice, vp, vcap} ->
          {cur_id, st} = alloc_mem(st, 2, 4)
          st = push(st, {:mstr, vp, cur_id, 0})
          st = push(st, {:mstr, vcap, cur_id, 1})
          {cv, st} = fresh(st)
          {cv, push(st, {:madr, cv, cur_id, 0})}
      end

    env =
      sig.params
      |> Enum.zip(param_vals)
      |> Map.new(fn {{pname, lay}, val} -> {pname, {val, lay}} end)

    st = %{st | env: env, cur: cur_v}
    stream? = buf_mode != :none and MapSet.member?(ctx.bcat.stream, fun.name)

    st =
      cond do
        sig.hidden ->
          {w, _align, :mem} = shape(sig.ret, st)
          st = into(body, sig.ret, {:ptr, rp, 0, w}, st)
          push(st, {:ret, [{rp, 0}]})

        sig.hfa_ret != nil and class(sig.ret, st) == :mem ->
          k = sig.hfa_ret
          {id, st} = alloc_mem(st, k, 4)
          st = into(body, sig.ret, {:mem, id, 0, k}, st)

          {fvs, st} =
            Enum.reduce(0..(k - 1), {[], st}, fn idx, {acc, st} ->
              {fv, st} = fresh_f(st)
              {acc ++ [fv], push(st, {:mldr, fv, id, idx})}
            end)

          push(st, {:ret, Enum.with_index(fvs, fn fv, idx -> {fv, {:sreg, idx}} end)})

        stream? ->
          {vs, st} = emit_stream_body(body, st)
          push(st, {:ret, Enum.with_index(vs)})

        class(sig.ret, st) == :s1 ->
          {[fv], st} = go_sc_as(body, sig.ret, st)
          push(st, {:ret, [{fv, {:sreg, 0}}]})

        true ->
          {vs, st} = go_sc_as(body, sig.ret, st)
          w = words(sig.ret, st)
          if length(vs) != w, do: raise("asm sel: result width #{length(vs)} != #{w}")
          push(st, {:ret, Enum.with_index(vs)})
      end

    lower_st(st, name, export?, note, prefix, out, ctx)
  end

  defp new_st(ctx, prefix, used, rod, nullary, out) do
    %{
      ctx: ctx,
      env: %{},
      ops: [],
      v: 0,
      fvars: MapSet.new(),
      mems: [],
      prefix: prefix,
      nlab: 0,
      elab: 0,
      used: used,
      rod: rod,
      nullary: nullary,
      out: out,
      cur: nil
    }
  end

  defp bind_param_vals(params, locs_list, st) do
    Enum.map_reduce(Enum.zip(params, locs_list), st, fn {{pname, lay}, locs}, st ->
      {w, _align, cls} = shape(lay, st)

      if length(locs) != w do
        raise "asm sel: param #{pname} is #{w} words, got #{length(locs)}"
      end

      if cls == :mem do
        param_parts(locs, st)
      else
        {vs, st} = bind_locs(locs, cls == :s1, st)
        {{:sc, vs}, st}
      end
    end)
  end

  defp lower_st(st, name, export?, note, prefix, out, ctx) do
    spec = %{
      name: name,
      export: export?,
      prefix: prefix <> "M",
      ops: Enum.reverse(st.ops),
      mems: Enum.reverse(st.mems),
      out_bytes: out,
      known: known_labels(ctx),
      fvars: st.fvars
    }

    {:ok, text} = AsmAlloc.lower(spec)
    text = if note, do: note <> "\n" <> text, else: text
    {text, st.used, st.rod, st.nullary}
  end

  defp known_labels(ctx) do
    extra =
      case Map.get(ctx, :bcat) do
        %{buf_labels: labels} -> Map.values(labels)
        _ -> []
      end

    MapSet.new(Map.values(ctx.names) ++ extra)
  end

  defp bind_locs(locs, float?, st) do
    Enum.map_reduce(locs, st, fn loc, st ->
      case loc do
        {:sreg, k} ->
          {v, st} = fresh_f(st)
          {v, push(st, {:bind, v, {:sreg, k}})}

        {:reg, n} ->
          {v, st} = fresh(st)
          {v, push(st, {:bind, v, {:reg, n}})}

        {:stack, off} ->
          {v, st} = if float?, do: fresh_f(st), else: fresh(st)
          {v, push(st, {:bind, v, {:in, off}})}
      end
    end)
  end

  # Register words are saved before anything clobbers r0-r3 or s0-s15.
  # Stack words stay incoming offsets. An unused word is never loaded.
  defp param_parts(locs, st) do
    {srcs, st} =
      Enum.map_reduce(locs, st, fn loc, st ->
        case loc do
          {:reg, n} ->
            {v, st} = fresh(st)
            {{:v, v}, push(st, {:bind, v, {:reg, n}})}

          {:sreg, k} ->
            {v, st} = fresh_f(st)
            {{:v, v}, push(st, {:bind, v, {:sreg, k}})}

          {:stack, off} ->
            {{:in, off}, st}
        end
      end)

    {{:parts, srcs}, st}
  end

  defp store_through(st, rs, rp, off) do
    if MapSet.member?(st.fvars, rs) do
      if off <= 1020 do
        push(
          st,
          {:fop, [], [rs], [], [rp], 0,
           fn [], [sf], [], [rb], [] -> ["  vstr.32 s#{sf}, [r#{rb}, ##{off}]"] end}
        )
      else
        push(
          st,
          {:fop, [], [rs], [], [rp], 1,
           fn [], [sf], [], [rb], [t] ->
             AsmAlloc.load32(t, off) ++
               ["  adds r#{t}, r#{t}, r#{rb}", "  vstr.32 s#{sf}, [r#{t}]"]
           end}
        )
      end
    else
      if off <= 124 do
        push(
          st,
          {:op, [], [rs, rp], 0, fn [], [rd, rb], [] -> ["  str r#{rd}, [r#{rb}, ##{off}]"] end}
        )
      else
        push(
          st,
          {:op, [], [rs, rp], 1,
           fn [], [rd, rb], [t] ->
             AsmAlloc.load32(t, off) ++ ["  adds r#{t}, r#{t}, r#{rb}", "  str r#{rd}, [r#{t}]"]
           end}
        )
      end
    end
  end

  # -- values -------------------------------------------------------------

  # `{:sc, vregs}`, `{:mem, id, word_off, words}`, `{:parts, sources}`,
  # or `{:ptr, rp, word_off, words}`. A source is `{:v, virtual}`,
  # `{:in, byte_off}`, `{:mem, id, word}`, or `{:ptr, rp, word}`.
  defp go({:var, x}, st) do
    {val, lay} = lookup!(st, x)

    case class(lay, st) do
      :mem ->
        if view?(val) do
          {val, st}
        else
          raise "asm sel: mem var #{x} is #{inspect(val)}"
        end

      _ ->
        {vs, st} = go_sc({:var, x}, st)
        {{:sc, vs}, st}
    end
  end

  defp go(tm, st) do
    lay = lay_of(tm, st)

    case class(lay, st) do
      :mem ->
        {w, align, :mem} = shape(lay, st)
        {id, st} = alloc_mem(st, w, align)
        dest = {:mem, id, 0, w}
        {dest, into(tm, lay, dest, st)}

      _ ->
        {vs, st} = go_sc(tm, st)
        if length(vs) != words(lay, st), do: raise("asm sel: width of #{tag_of(tm)}")
        {{:sc, vs}, st}
    end
  end

  defp go_sc_as({:match, s, arms}, want_lay, st) do
    if class(want_lay, st) == :mem, do: throw({:scope, "match result is a memory value"})
    match_sc_as(s, arms, want_lay, st)
  end

  defp go_sc_as({:let, x, lay, _g, val, body}, want_lay, st) do
    {v, st} = bind_val(val, lay, st)
    env = st.env
    {vs, st} = go_sc_as(body, want_lay, bind(st, x, v, lay))
    {vs, %{st | env: env}}
  end

  defp go_sc_as({:letp, a, b, e, body}, want_lay, %{ctx: %{heap?: true}} = st) do
    letp_emit(a, b, e, body, {:sc, want_lay}, st)
  end

  defp go_sc_as(tm, want_lay, st) do
    have_lay = lay_of(tm, st)
    {vs, st} = go_sc(tm, st)
    coerce_sc(vs, have_lay, want_lay, st)
  end

  defp coerce_sc(vs, lay, lay, st), do: {vs, st}

  defp coerce_sc(vs, have_lay, :opaque, st) do
    AsmProto.slot_ok!(have_lay, st.ctx)

    case vs do
      [w0] ->
        {w0, st} =
          if MapSet.member?(st.fvars, w0) do
            {g0, st} = fresh(st)
            {g0, push(st, {:mov, g0, w0})}
          else
            {w0, st}
          end

        {z, st} = imm(0, st)
        {[w0, z], st}

      [_, _] ->
        {vs, st}
    end
  end

  defp coerce_sc(vs, :opaque, want_lay, st) do
    AsmProto.slot_ok!(want_lay, st.ctx)

    case shape(want_lay, st) do
      {1, _, :s1} ->
        [w0, _w1] = two(vs, "unpack")
        {vf, st} = fresh_f(st)
        {[vf], push(st, {:mov, vf, w0})}

      {1, _, _} ->
        [w0, _w1] = two(vs, "unpack")
        {[w0], st}

      {2, _, _} ->
        {vs, st}
    end
  end

  defp coerce_sc([v] = vs, have_lay, want_lay, st) do
    want_s? = class(want_lay, st) == :s1
    have_s? = MapSet.member?(st.fvars, v)

    cond do
      want_s? and not have_s? ->
        {vf, st} = fresh_f(st)
        {[vf], push(st, {:mov, vf, v})}

      not want_s? and have_s? and class(have_lay, st) == :s1 ->
        {vg, st} = fresh(st)
        {[vg], push(st, {:mov, vg, v})}

      true ->
        {vs, st}
    end
  end

  defp coerce_sc(vs, _have_lay, _want_lay, st), do: {vs, st}

  defp go_sc({:var, x}, st) do
    {val, lay} = lookup!(st, x)

    if width(val) == words(lay, st) do
      materialize_words_as(val, lay, st)
    else
      raise "asm sel: #{x} is #{inspect(val)}"
    end
  end

  defp go_sc({:f32, op, _args}, %{ctx: %{fpu?: false} = ctx}) do
    throw({:scope, AsmScope.f32_op_no_fpu(op, Map.get(ctx, :cpu, :cortex_m0))})
  end

  defp go_sc({:f32, {:flit, bits}, []}, st) when is_integer(bits) do
    {vd, st} = fresh_f(st)

    st =
      push(
        st,
        {:fop, [vd], [], [], [], 1,
         fn [sd], [], [], [], [rt] -> movw_movt(rt, bits) ++ ["  vmov s#{sd}, r#{rt}"] end}
      )

    {[vd], st}
  end

  defp go_sc({:f32, :fneg, [a]}, st) do
    {[fa], st} = go_sc_as(a, :f32, st)
    {vd, st} = fresh_f(st)

    st =
      push(
        st,
        {:fop, [vd], [fa], [], [], 0,
         fn [sd], [sa], [], [], [] -> ["  vneg.f32 s#{sd}, s#{sa}"] end}
      )

    {[vd], st}
  end

  defp go_sc({:f32, :frsqrt, [a]}, st) do
    {[fa], st} = go_sc_as(a, :f32, st)
    {vd, st} = fresh_f(st)

    st =
      st
      |> need("muro_f32_rsqrt")
      |> push({:call, "muro_f32_rsqrt", [{fa, {:sreg, 0}}], [{vd, {:sreg, 0}}]})

    {[vd], st}
  end

  defp go_sc({:f32, op, [a, b]}, st) when op in [:fadd, :fsub, :fmul, :fdiv] do
    {[fa], st} = go_sc_as(a, :f32, st)
    {[fb], st} = go_sc_as(b, :f32, st)
    {vd, st} = fresh_f(st)
    {[lok], st} = elabs(st, 1)

    mnem =
      case op do
        :fadd -> "vadd.f32"
        :fsub -> "vsub.f32"
        :fmul -> "vmul.f32"
        :fdiv -> "vdiv.f32"
      end

    st =
      push(
        st,
        {:fop, [vd], [fa, fb], [], [], 1,
         fn [sd], [sa, sb], [], [], [rt] ->
           [
             "  #{mnem} s#{sd}, s#{sa}, s#{sb}",
             "  vcmp.f32 s#{sd}, s#{sd}",
             "  vmrs APSR_nzcv, FPSCR",
             "  bvc #{lok}",
             "  movw r#{rt}, #0",
             "  movt r#{rt}, #0x7fc0",
             "  vmov s#{sd}, r#{rt}",
             "#{lok}:"
           ]
         end}
      )

    {[vd], st}
  end

  defp go_sc({:f32, op, [a, b]}, st) when op in [:fmin, :fmax] do
    helper = if op == :fmin, do: "muro_f32_min", else: "muro_f32_max"
    {[fa], st} = go_sc_as(a, :f32, st)
    {[fb], st} = go_sc_as(b, :f32, st)
    {vd, st} = fresh_f(st)

    st =
      st
      |> need(helper)
      |> push({:call, helper, [{fa, {:sreg, 0}}, {fb, {:sreg, 1}}], [{vd, {:sreg, 0}}]})

    {[vd], st}
  end

  defp go_sc({:f32, op, [a, b]}, st) when op in [:flt, :fle] do
    cc = if op == :flt, do: "mi", else: "ls"
    {[fa], st} = go_sc_as(a, :f32, st)
    {[fb], st} = go_sc_as(b, :f32, st)
    {vd, st} = fresh(st)

    st =
      push(
        st,
        {:fop, [], [fa, fb], [vd], [], 0,
         fn [], [sa, sb], [rd], [], [] ->
           [
             "  movs r#{rd}, #0",
             "  vcmp.f32 s#{sa}, s#{sb}",
             "  vmrs APSR_nzcv, FPSCR",
             "  it #{cc}",
             "  mov#{cc} r#{rd}, #1"
           ]
         end}
      )

    {[vd], st}
  end

  defp go_sc({:wrd, _, bool, []}, st) when bool in [true, false] do
    {v, st} = imm(if(bool, do: 1, else: 0), st)
    {[v], st}
  end

  defp go_sc({:wrd, _, {:lit, k, n}, []}, st) when k in [:u8, :u32] do
    {v, st} = imm(n &&& 0xFFFFFFFF, st)
    {[v], st}
  end

  defp go_sc({:wrd, _, {:lit, k, n}, []}, st) when k in [:u64, :i64] do
    {lo, st} = imm(n &&& 0xFFFFFFFF, st)
    {hi, st} = imm(n >>> 32 &&& 0xFFFFFFFF, st)
    {[lo, hi], st}
  end

  defp go_sc({:wrd, k, :mul, [a, b]}, st) when k in [:u64, :i64] do
    {va, st} = go_sc_as(a, k, st)
    {vb, st} = go_sc_as(b, k, st)
    [a0, a1] = two(va, "umul a")
    [b0, b1] = two(vb, "umul b")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    st = need(st, "muro_umul64")

    st =
      push(
        st,
        {:call, "muro_umul64",
         [{a0, {:reg, 0}}, {a1, {:reg, 1}}, {b0, {:reg, 2}}, {b1, {:reg, 3}}],
         [{d0, {:reg, 0}}, {d1, {:reg, 1}}]}
      )

    {[d0, d1], st}
  end

  # Tag in the first result, value in the second. Two distinct zeros:
  # one virtual register must not fill both high halves.
  defp go_sc({:wrd, k, op, [a, b]}, st) when k in [:u8, :u32] and op in [:div, :rem] do
    helper = AsmProto.div_helper(op)
    {va, st} = go_sc_as(a, k, st)
    {vb, st} = go_sc_as(b, k, st)
    [a0] = one_list(va, "div a")
    [b0] = one_list(vb, "div b")
    {z1, st} = imm(0, st)
    {z3, st} = imm(0, st)
    {tag, st} = fresh(st)
    {quot, st} = fresh(st)
    st = need(st, helper)

    st =
      push(
        st,
        {:call, helper, [{a0, {:reg, 0}}, {z1, {:reg, 1}}, {b0, {:reg, 2}}, {z3, {:reg, 3}}],
         [{tag, {:reg, 0}}, {quot, {:reg, 1}}]}
      )

    case k do
      :u32 ->
        {[tag, quot], st}

      :u8 ->
        {q2, st} = fresh(st)
        st = fx(st, [q2], [quot], [0], [0], [0], ["  uxtb r0, r0"])
        {[tag, q2], st}
    end
  end

  defp go_sc({:wrd, :i64, op, [a, b]}, st) when op in [:lt, :le] do
    helper = if op == :lt, do: "muro_slt64", else: "muro_sle64"
    {va, st} = go_sc_as(a, :i64, st)
    {vb, st} = go_sc_as(b, :i64, st)
    [a0, a1] = two(va, "cmp a")
    [b0, b1] = two(vb, "cmp b")
    {d, st} = fresh(st)
    st = need(st, helper)

    st =
      push(
        st,
        {:call, helper, [{a0, {:reg, 0}}, {a1, {:reg, 1}}, {b0, {:reg, 2}}, {b1, {:reg, 3}}],
         [{d, {:reg, 0}}]}
      )

    {[d], st}
  end

  defp go_sc({:wrd, k, op, [a, b]}, st)
       when k in [:u8, :u32, :u64, :i64] and
              op in [:add, :sub, :mul, :and, :or, :xor, :eq, :lt, :le] do
    w = if k in [:u64, :i64], do: 2, else: 1
    {va, st} = go_sc_as(a, k, st)
    {vb, st} = go_sc_as(b, k, st)
    if length(va) != w or length(vb) != w, do: raise("asm sel: #{op} width")
    {lines, outs} = word_lines(k, op)
    {ds, st} = fresh_n(outs, st)
    in_regs = if w == 2, do: [0, 1, 2, 3], else: [0, 2]
    out_regs = Enum.to_list(0..(outs - 1))
    {ds, fx(st, ds, va ++ vb, in_regs, out_regs, [0, 1, 2, 3], lines)}
  end

  defp go_sc({:wrd, k, :not, [a]}, st) when k in [:u8, :u32, :u64, :i64] do
    {va, st} = go_sc_as(a, k, st)
    w = if k in [:u64, :i64], do: 2, else: 1
    if length(va) != w, do: raise("asm sel: not width")

    lines =
      case k do
        :u8 -> ["  mvns r0, r0", "  uxtb r0, r0"]
        :u32 -> ["  mvns r0, r0"]
        k when k in [:u64, :i64] -> ["  mvns r0, r0", "  mvns r1, r1"]
      end

    regs = Enum.to_list(0..(w - 1))
    {ds, st} = fresh_n(w, st)
    {ds, fx(st, ds, va, regs, regs, regs, lines)}
  end

  defp go_sc({:wrd, k, {:cast, k}, [a]}, st) when k in [:u8, :u32, :u64, :i64] do
    src = lay_of(a, st)
    {va, st} = go_sc(a, st)
    cast_sc(src, k, va, st)
  end

  defp go_sc({:wrd, k, {:of, k}, [t]}, st) when k in [:u8, :u32, :u64, :i64] do
    case Muro.Word.nat_closed(t) do
      {:ok, n} ->
        go_sc({:wrd, k, {:lit, k, Muro.Word.residue(k, n)}, []}, st)

      :error ->
        # U8, U32, and U64 of an open Nat are the checked word. toI64
        # of an open Nat stays outside this image.
        tlay = lay_of(t, st)

        if k != :i64 and (tlay == :nat or (st.ctx.heap? and tlay == :opaque)) do
          nat_to_word(k, t, st)
        else
          throw({:scope, AsmScope.open_nat(k)})
        end
    end
  end

  defp go_sc({:wrd, k, op, [a, amt]}, st)
       when k in [:u8, :u32, :u64, :i64] and op in [:shl, :shr] do
    case Muro.Word.nat_closed(amt) do
      {:ok, s} ->
        {va, st} = go_sc_as(a, k, st)
        shift_sc(k, op, s, va, st)

      :error ->
        throw({:scope, AsmScope.open_shift(k)})
    end
  end

  defp go_sc({:wrd, k, :some, [t]}, st) do
    play = if k == :opaque, do: lay_of(t, st), else: k
    _ = shape({:opt, play}, st)

    case class(play, st) do
      :r1 ->
        {vs, st} = go_sc_as(t, play, st)
        [v] = one_list(vs, "wsome")
        {tag, st} = imm(1, st)
        {[tag, v], st}

      :s1 ->
        {vs, st} = go_sc_as(t, play, st)
        [vf] = one_list(vs, "wsome")
        {v, st} = fresh(st)
        st = push(st, {:mov, v, vf})
        {tag, st} = imm(1, st)
        {[tag, v], st}

      _ ->
        throw({:scope, "wsome payload is not a one-word value"})
    end
  end

  defp go_sc({:wrd, _, :none, []}, st) do
    {z0, st} = imm(0, st)
    {z1, st} = imm(0, st)
    {[z0, z1], st}
  end

  defp go_sc({:con, data, ctor, args}, st) do
    cond do
      AsmProto.heap_boxed?({:data, data}, st.ctx) ->
        go_boxed_con(data, ctor, args, st)

      args == [] ->
        {v, st} = imm(AsmProto.ctor_index(st.ctx, data, ctor), st)
        {[v], st}

      length(args) == 1 ->
        [arg] = args

        case shape({:data, data}, st) do
          {1, 4, cls} when cls in [:r1, :s1] ->
            {[{_f, flay, 0}], 1, 4} = AsmProto.struct_of(data, st.ctx)
            go_sc_as(arg, flay, st)

          _ ->
            throw({:scope, "constructor of #{data} is not a one-word value"})
        end

      true ->
        throw({:scope, "constructor of #{data} is not a one-word value"})
    end
  end

  defp go_sc({:pair, a, b}, %{ctx: %{heap?: true}} = st) do
    AsmProto.slot_ok!(lay_of(a, st), st.ctx)
    AsmProto.slot_ok!(lay_of(b, st), st.ctx)
    {va, st} = go_sc_as(a, :opaque, st)
    {vb, st} = go_sc_as(b, :opaque, st)
    [a0, a1] = two(va, "pair fst")
    [b0, b1] = two(vb, "pair snd")
    {sz_v, st} = imm(16, st)
    {ptr_v, st} = fresh(st)

    st =
      st
      |> need("muro_alloc")
      |> push({:call, "muro_alloc", [{sz_v, {:reg, 0}}], [{ptr_v, {:reg, 0}}]})

    st =
      st
      |> store_through(a0, ptr_v, 0)
      |> store_through(a1, ptr_v, 4)
      |> store_through(b0, ptr_v, 8)
      |> store_through(b1, ptr_v, 12)

    {[ptr_v], st}
  end

  defp go_sc({:letp, a, b, e, body}, %{ctx: %{heap?: true}} = st) do
    lay = lay_of({:letp, a, b, e, body}, st)
    if class(lay, st) == :mem, do: throw({:scope, "let of pair result is a memory value"})
    letp_emit(a, b, e, body, {:sc, lay}, st)
  end

  defp go_sc({:call, f, args}, st) do
    sig = sig!(st, f)

    if sig.hidden or (sig.hfa_ret != nil and class(sig.ret, st) == :mem),
      do: throw({:scope, "call of #{f} returns a memory value"})

    {rets, st} = fresh_for_lay(sig.ret, st)
    {vals, st} = eval_params(args, sig.params, st)
    {rets, emit_call_vals(f, vals, nil, rets, st)}
  end

  defp go_sc({:let, x, lay, _g, val, body}, st) do
    {v, st} = bind_val(val, lay, st)
    env = st.env
    {vs, st} = go_sc(body, bind(st, x, v, lay))
    {vs, %{st | env: env}}
  end

  defp go_sc({:match, s, arms} = tm, st) do
    lay = lay_of(tm, st)
    if class(lay, st) == :mem, do: throw({:scope, "match result is a memory value"})
    match_sc_as(s, arms, lay, st)
  end

  defp go_sc({:byt, ""}, st) do
    st = need(st, "muro_empty_bytes")
    {p, st} = pool_reg(st, "muro_empty_bytes")
    {n, st} = imm(0, st)
    {[p, n], st}
  end

  defp go_sc({:byt, bin}, st) when is_binary(bin) do
    {lab, st} = rod_put(st, bin)
    {p, st} = pool_reg(st, lab)
    {n, st} = imm(byte_size(bin), st)
    {[p, n], st}
  end

  defp go_sc({:bcat, _, _} = tm, st) do
    if is_nil(st.cur), do: throw({:scope, AsmScope.term(tm)})
    pieces = AsmBcat.flatten(tm)

    case AsmBcat.last_non_stream(pieces, st.ctx.bcat) do
      nil ->
        {start_v, st} = load_cur_p(st)
        st = Enum.reduce(pieces, st, &emit_append/2)
        finish_slice(start_v, st)

      last_ns ->
        {prefix, suffix} = Enum.split(pieces, last_ns + 1)

        {items, st} =
          Enum.map_reduce(prefix, st, fn
            {:byt, _} = p, st ->
              {{:defer, p}, st}

            {:var, _} = p, st ->
              {{:defer, p}, st}

            p, st ->
              {vs, st} = go_sc(p, st)
              [vp, vn] = two(vs, "bcat piece")
              {{:slice, vp, vn}, st}
          end)

        {start_v, st} = load_cur_p(st)

        st =
          Enum.reduce(items, st, fn
            {:defer, p}, st -> emit_append(p, st)
            {:slice, vp, vn}, st -> put_slice(vp, vn, st)
          end)

        st = Enum.reduce(suffix, st, &emit_append/2)
        finish_slice(start_v, st)
    end
  end

  defp go_sc({:blen, s}, st) do
    {vs, st} = go_sc_as(s, :slice, st)
    [_p, n] = two(vs, "blen")
    {lo, st} = fresh(st)
    st = copy_to([lo], [n], st)
    {hi, st} = imm(0, st)
    {[lo, hi], st}
  end

  defp go_sc({:bget, s, i}, st) do
    {vs, st} = go_sc_as(s, :slice, st)
    {vi, st} = go_sc_as(i, :u64, st)
    [p, n] = two(vs, "bget s")
    [ilo, ihi] = two(vi, "bget i")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[ln, ld], st} = elabs(st, 2)

    lines = [
      "  cmp r1, #0",
      "  bne #{ln}",
      "  cmp r0, r3",
      "  bhs #{ln}",
      "  ldrb r1, [r2, r0]",
      "  movs r0, #1",
      "  b #{ld}",
      "#{ln}:",
      "  movs r0, #0",
      "  movs r1, #0",
      "#{ld}:"
    ]

    st = fx(st, [d0, d1], [ilo, ihi, p, n], [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], lines)
    {[d0, d1], st}
  end

  defp go_sc({:bsub, s, o, n}, st) do
    {vs, st} = go_sc_as(s, :slice, st)
    {vo, st} = go_sc_as(o, :u64, st)
    {vn, st} = go_sc_as(n, :u64, st)
    [sp, sn] = two(vs, "bsub s")
    [olo, ohi] = two(vo, "bsub o")
    [nlo, nhi] = two(vn, "bsub n")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[lempty, ldone, lw, lj], st} = elabs(st, 4)
    st = need(st, "muro_empty_bytes")

    lines =
      [
        "  orrs r3, r1",
        "  cmp r3, #0",
        "  bne #{lempty}",
        "  cmp r2, r5",
        "  bhi #{lempty}",
        "  subs r3, r5, r2",
        "  cmp r0, r3",
        "  bhi #{lempty}",
        "  adds r3, r4, r2",
        "  movs r1, r0",
        "  movs r0, r3",
        "  b #{ldone}",
        "#{lempty}:"
      ] ++ pool_lines(0, "muro_empty_bytes", lw, lj) ++ ["  movs r1, #0", "#{ldone}:"]

    st =
      fx(
        st,
        [d0, d1],
        [nlo, nhi, olo, ohi, sp, sn],
        [0, 1, 2, 3, 4, 5],
        [0, 1],
        [0, 1, 2, 3, 4, 5],
        lines
      )

    {[d0, d1], st}
  end

  defp go_sc({:beq, a, b}, st) do
    {va, st} = go_sc_as(a, :slice, st)
    {vb, st} = go_sc_as(b, :slice, st)
    [a0, a1] = two(va, "beq a")
    [b0, b1] = two(vb, "beq b")
    {d, st} = fresh(st)
    st = need(st, "muro_slice_eq")

    st =
      push(
        st,
        {:call, "muro_slice_eq",
         [{a0, {:reg, 0}}, {a1, {:reg, 1}}, {b0, {:reg, 2}}, {b1, {:reg, 3}}], [{d, {:reg, 0}}]}
      )

    {[d], st}
  end

  defp go_sc({tag, s, b}, st) when tag in [:btil, :baft] do
    helper = if tag == :btil, do: "muro_slice_until", else: "muro_slice_after"
    st = need(st, helper)
    st = if tag == :baft, do: need(st, "muro_empty_bytes"), else: st
    {vs, st} = go_sc_as(s, :slice, st)
    {vb, st} = go_sc_as(b, :u8, st)
    [byte] = one_list(vb, "slice byte")
    [p, n] = two(vs, "slice")
    {dp, st} = fresh(st)
    {dn, st} = fresh(st)

    st =
      push(
        st,
        {:call, helper, [{p, {:reg, 0}}, {n, {:reg, 1}}, {byte, {:reg, 2}}],
         [{dp, {:reg, 0}}, {dn, {:reg, 1}}]}
      )

    {[dp, dn], st}
  end

  defp go_sc({:bfold, step, caps, z, s}, st) do
    if class(sig!(st, step).ret, st) == :mem,
      do: throw({:scope, "sliceFold step #{step} returns a memory value"})

    fold(step, caps, z, s, nil, st)
  end

  defp go_sc(:ze, st) do
    {lo, st} = imm(0, st)
    {hi, st} = imm(0, st)
    {[lo, hi], st}
  end

  defp go_sc({:nat, n}, st) when is_integer(n) and n >= 0 do
    if n > NatPrim.u64_max() do
      throw({:nat_range, NatPrim.numeral_error()})
    else
      {lo, st} = imm(n &&& 0xFFFFFFFF, st)
      {hi, st} = imm(n >>> 32 &&& 0xFFFFFFFF, st)
      {[lo, hi], st}
    end
  end

  defp go_sc({:su, t}, st) do
    {vs, st} = go_sc_as(t, :nat, st)
    [lo, hi] = two(vs, "suc")
    {one, st} = imm(1, st)
    {zero, st} = imm(0, st)
    checked_add(st, [lo, hi, one, zero])
  end

  defp go_sc({:nchk, :plus, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "plus a")
    [b0, b1] = two(vb, "plus b")
    checked_add(st, [a0, a1, b0, b1])
  end

  defp go_sc({:nchk, :times, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "times a")
    [b0, b1] = two(vb, "times b")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    st = st |> need("muro_nmul64") |> need("muro_nmul_wide") |> need("muro_trap")

    st =
      fx(st, [d0, d1], [a0, a1, b0, b1], [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], [
        "  bl muro_nmul64"
      ])

    {[d0, d1], st}
  end

  defp go_sc({:nchk, :max, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "max a")
    [b0, b1] = two(vb, "max b")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[ltake, ldone], st} = elabs(st, 2)

    lines = [
      "  cmp r1, r3",
      "  bhi #{ldone}",
      "  blo #{ltake}",
      "  cmp r0, r2",
      "  bhs #{ldone}",
      "#{ltake}:",
      "  movs r0, r2",
      "  movs r1, r3",
      "#{ldone}:"
    ]

    {[d0, d1], fx(st, [d0, d1], [a0, a1, b0, b1], [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], lines)}
  end

  defp go_sc({:nchk, :min, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "min a")
    [b0, b1] = two(vb, "min b")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[ltake, ldone], st} = elabs(st, 2)

    lines = [
      "  cmp r1, r3",
      "  blo #{ldone}",
      "  bhi #{ltake}",
      "  cmp r0, r2",
      "  bls #{ldone}",
      "#{ltake}:",
      "  movs r0, r2",
      "  movs r1, r3",
      "#{ldone}:"
    ]

    {[d0, d1], fx(st, [d0, d1], [a0, a1, b0, b1], [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], lines)}
  end

  defp go_sc({:nchk, :minus, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "minus a")
    [b0, b1] = two(vb, "minus b")
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[ldone], st} = elabs(st, 1)

    lines = [
      "  subs r0, r0, r2",
      "  sbcs r1, r1, r3",
      "  bcs #{ldone}",
      "  movs r0, #0",
      "  movs r1, #0",
      "#{ldone}:"
    ]

    {[d0, d1], fx(st, [d0, d1], [a0, a1, b0, b1], [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], lines)}
  end

  defp go_sc({:nchk, :compare, a, b}, st) do
    {va, st} = go_sc_as(a, :nat, st)
    {vb, st} = go_sc_as(b, :nat, st)
    [a0, a1] = two(va, "compare a")
    [b0, b1] = two(vb, "compare b")
    lt = AsmProto.ctor_index(st.ctx, "Ordering", "lt")
    eq = AsmProto.ctor_index(st.ctx, "Ordering", "eq")
    gt = AsmProto.ctor_index(st.ctx, "Ordering", "gt")
    {d, st} = fresh(st)
    {[llt, lgt, ldone], st} = elabs(st, 3)

    lines = [
      "  cmp r1, r3",
      "  blo #{llt}",
      "  bhi #{lgt}",
      "  cmp r0, r2",
      "  blo #{llt}",
      "  bhi #{lgt}",
      "  movs r0, ##{eq}",
      "  b #{ldone}",
      "#{llt}:",
      "  movs r0, ##{lt}",
      "  b #{ldone}",
      "#{lgt}:",
      "  movs r0, ##{gt}",
      "#{ldone}:"
    ]

    {[d], fx(st, [d], [a0, a1, b0, b1], [0, 1, 2, 3], [0], [0, 1, 2, 3], lines)}
  end

  defp go_sc({:wrd, k, :ton, [t]}, st) when k in [:u8, :u32, :u64] do
    {vs, st} = go_sc_as(t, k, st)

    case k do
      :u64 ->
        [lo, hi] = two(vs, "toNat")
        {[lo, hi], st}

      :u32 ->
        [lo] = one_list(vs, "toNat")
        {hi, st} = imm(0, st)
        {[lo, hi], st}

      :u8 ->
        [lo] = one_list(vs, "toNat")
        {z, st} = fresh(st)
        st = fx(st, [z], [lo], [0], [0], [0], ["  uxtb r0, r0"])
        {hi, st} = imm(0, st)
        {[z, hi], st}
    end
  end

  defp go_sc(tm, _st), do: throw({:scope, AsmScope.term(tm)})

  defp go_boxed_con(data, ctor, [], st) do
    {tag, [], 1} = AsmProto.boxed_ctor_layout(data, ctor, st.ctx)
    sym = AsmProto.boxed_ctor_sym(data, ctor, st.ctx)
    st = nullary_put(st, sym, tag)
    {p, st} = pool_reg(st, sym)
    {[p], st}
  end

  defp go_boxed_con(data, ctor, args, st) do
    {tag, placed, total_words} = AsmProto.boxed_ctor_layout(data, ctor, st.ctx)

    if length(args) != length(placed) do
      throw({:scope, "constructor of #{data} has #{length(args)} arguments"})
    end

    {fvals, st} =
      Enum.zip(args, placed)
      |> Enum.map_reduce(st, fn {arg, {_fname, flay, foff, fw}}, st ->
        {val, st} = bind_val(arg, flay, st)
        {{val, foff, fw}, st}
      end)

    {sz_v, st} = imm(4 * total_words, st)
    {ptr_v, st} = fresh(st)

    st =
      st
      |> need("muro_alloc")
      |> push({:call, "muro_alloc", [{sz_v, {:reg, 0}}], [{ptr_v, {:reg, 0}}]})

    {tag_v, st} = imm(tag, st)
    st = store_through(st, tag_v, ptr_v, 0)

    st =
      Enum.reduce(fvals, st, fn {val, foff, fw}, st ->
        copy_val(val, {:ptr, ptr_v, foff, fw}, st)
      end)

    {[ptr_v], st}
  end

  defp letp_emit(a, b, e, body, mode, st) do
    {la, lb} =
      case lay_of(e, st) do
        {:pair, x, y} -> {x, y}
        :opaque -> {:opaque, :opaque}
        _ -> throw({:scope, "let of a non-pair"})
      end

    {ev, st} = go_sc_as(e, {:pair, la, lb}, st)
    [ptr_v] = one_list(ev, "letp")
    env = st.env

    st =
      if a != b and AsmProto.uses_var?(body, a) do
        {avs, st} = materialize_words_as({:ptr, ptr_v, 0, words(la, st)}, la, st)
        bind(st, a, {:sc, avs}, la)
      else
        st
      end

    st =
      if AsmProto.uses_var?(body, b) do
        {bvs, st} = materialize_words_as({:ptr, ptr_v, 2, words(lb, st)}, lb, st)
        bind(st, b, {:sc, bvs}, lb)
      else
        st
      end

    case mode do
      {:sc, want_lay} ->
        {vs, st} = go_sc_as(body, want_lay, st)
        {vs, %{st | env: env}}

      {:into, rlay, dest} ->
        %{into(body, rlay, dest, st) | env: env}

      :append ->
        %{emit_append(body, st) | env: env}
    end
  end

  # adds/adcs of a 64-bit pair already in r0:r1 and r2:r3. Carry out of
  # the high word is the overflow, and that path does not return.
  defp checked_add(st, inputs) do
    {d0, st} = fresh(st)
    {d1, st} = fresh(st)
    {[lok], st} = elabs(st, 1)
    st = need(st, "muro_trap")

    lines = [
      "  adds r0, r0, r2",
      "  adcs r1, r1, r3",
      "  bcc #{lok}",
      "  bl muro_trap",
      "#{lok}:"
    ]

    {[d0, d1], fx(st, [d0, d1], inputs, [0, 1, 2, 3], [0, 1], [0, 1, 2, 3], lines)}
  end

  defp nat_to_word(:u64, t, st), do: go_sc_as(t, :nat, st)

  defp nat_to_word(:u32, t, st) do
    {vs, st} = go_sc_as(t, :nat, st)
    [lo, _hi] = two(vs, "toU32")
    {[lo], st}
  end

  defp nat_to_word(:u8, t, st) do
    {vs, st} = go_sc_as(t, :nat, st)
    [lo, _hi] = two(vs, "toU8")
    {z, st} = fresh(st)
    st = fx(st, [z], [lo], [0], [0], [0], ["  uxtb r0, r0"])
    {[z], st}
  end

  defp into(tm, lay, dest, st) do
    if class(lay, st) != :mem,
      do: throw({:scope, "#{AsmScope.layout_name(lay)} is not returned through memory"})

    if words(lay, st) != width(dest), do: raise("asm sel: into width")
    env = st.env
    %{into0(tm, lay, dest, st) | env: env}
  end

  defp into0({:var, x}, lay, dest, st) do
    {val, have} = lookup!(st, x)

    if width(val) != words(lay, st) or words(have, st) != words(lay, st) do
      raise "asm sel: into var"
    end

    copy_val(val, dest, st)
  end

  defp into0({:con, data, _ctor, args}, {:data, data}, dest, st) do
    {fields, words, _} = AsmProto.struct_of(data, st.ctx)

    if length(fields) != length(args),
      do: throw({:scope, "constructor of #{data} has #{length(args)} arguments"})

    {st, covered} = into_fields(fields, args, dest, st)
    pad(dest, words, covered, st)
  end

  defp into0({:call, f, args}, _lay, dest, st) do
    sig = sig!(st, f)

    cond do
      sig.hidden ->
        {vals, st} = eval_params(args, sig.params, st)
        emit_call_vals(f, vals, dest, [], st)

      sig.hfa_ret != nil and class(sig.ret, st) == :mem ->
        {vals, st} = eval_params(args, sig.params, st)
        {rets, st} = fresh_f_n(sig.hfa_ret, st)
        st = emit_call_vals(f, vals, nil, rets, st)
        store_words_at(rets, dest, 0, st)

      true ->
        throw({:scope, "call of #{f} returns a register value"})
    end
  end

  defp into0({:let, x, lay, _g, val, {:var, x}}, rlay, dest, st) do
    if words(lay, st) != words(rlay, st), do: raise("asm sel: let result width")
    into(val, lay, dest, st)
  end

  defp into0({:wrd, k, op, [a, b]}, {:opt, k}, dest, st)
       when (k == :u64 and op in [:div, :rem]) or
              (k == :i64 and op in [:div, :rem, :cadd, :csub, :cmul]) do
    helper = AsmProto.opt_helper(k, op)
    {va, st} = go_sc_as(a, k, st)
    {vb, st} = go_sc_as(b, k, st)
    [a0, a1] = two(va, "div a")
    [b0, b1] = two(vb, "div b")
    {tag, st} = fresh(st)
    {lo, st} = fresh(st)
    {hi, st} = fresh(st)
    st = need(st, helper)

    st =
      push(
        st,
        {:call, helper, [{a0, {:reg, 0}}, {a1, {:reg, 1}}, {b0, {:reg, 2}}, {b1, {:reg, 3}}],
         [{tag, {:reg, 0}}, {lo, {:reg, 1}}, {hi, {:reg, 2}}]}
      )

    {z, st} = imm(0, st)
    store_words_at([tag, z, lo, hi], dest, 0, st)
  end

  defp into0({:wrd, _, :some, [t]}, {:opt, k}, dest, st) when k in [:u64, :i64] do
    {vs, st} = go_sc_as(t, k, st)
    [lo, hi] = two(vs, "some 64")
    {tag, st} = imm(1, st)
    {z, st} = imm(0, st)
    store_words_at([tag, z, lo, hi], dest, 0, st)
  end

  defp into0({:wrd, _, :none, []}, {:opt, k}, dest, st) when k in [:u64, :i64] do
    {zs, st} = zeros(4, st)
    store_words_at(zs, dest, 0, st)
  end

  defp into0({:let, x, lay, _g, val, body}, rlay, dest, st) do
    {v, st} = bind_val(val, lay, st)
    into(body, rlay, dest, bind(st, x, v, lay))
  end

  defp into0({:letp, a, b, e, body}, rlay, dest, %{ctx: %{heap?: true}} = st) do
    letp_emit(a, b, e, body, {:into, rlay, dest}, st)
  end

  defp into0({:match, _, _} = tm, lay, dest, st), do: match_into(tm, lay, dest, st)

  defp into0({:bfold, step, caps, z, s}, _lay, dest, st) do
    if class(sig!(st, step).ret, st) != :mem,
      do: throw({:scope, "sliceFold step #{step} returns a register value"})

    fold(step, caps, z, s, dest, st)
  end

  defp into0(tm, _lay, _dest, _st), do: throw({:scope, AsmScope.term(tm)})

  defp into_fields(fields, args, dest, st) do
    Enum.zip(fields, args)
    |> Enum.reduce({st, []}, fn {{_f, flay, foff}, arg}, {st, cov} ->
      fw = words(flay, st)
      cov = cov ++ Enum.to_list(foff..(foff + fw - 1))

      st =
        if class(flay, st) == :mem do
          into(arg, flay, slice_view(dest, foff, fw), st)
        else
          {vs, st} = go_sc_as(arg, flay, st)
          if length(vs) != fw, do: raise("asm sel: field width")
          store_words_at(vs, dest, foff, st)
        end

      {st, cov}
    end)
  end

  defp pad(dest, words, covered, st) do
    missing = for i <- 0..(words - 1), i not in covered, do: i

    case missing do
      [] ->
        st

      _ ->
        {z, st} = imm(0, st)
        Enum.reduce(missing, st, fn i, st -> store_word(dest, i, z, st) end)
    end
  end

  # -- calls and folds ----------------------------------------------------

  defp eval_params(args, params, st) do
    if length(args) != length(params),
      do: throw({:scope, "call has #{length(args)} arguments"})

    Enum.map_reduce(Enum.zip(args, params), st, fn {a, {_name, lay}}, st ->
      bind_val(a, lay, st)
    end)
  end

  defp emit_stream_body(tm, st) do
    {start_v, st} = load_cur_p(st)
    st = emit_append(tm, st)
    finish_slice(start_v, st)
  end

  defp emit_append({:byt, ""}, st), do: st

  defp emit_append({:bcat, a, b}, st) do
    st = emit_append(a, st)
    emit_append(b, st)
  end

  defp emit_append({:call, f, args} = tm, st) do
    if MapSet.member?(st.ctx.bcat.stream, f) and
         not Enum.any?(args, &AsmBcat.term_uses_bcat?(&1, st.ctx.bcat.funs)) do
      sig = sig!(st, f)
      {vals, st} = eval_params(args, sig.params, st)
      emit_call_vals(f, vals, nil, [], st)
    else
      append_slice(tm, st)
    end
  end

  defp emit_append({:let, x, lay, _g, val, body} = tm, st) do
    if not AsmBcat.term_uses_bcat?(val, st.ctx.bcat.funs) and
         AsmBcat.pure_stream_tm?(body, st.ctx.bcat) do
      {v, st} = bind_val(val, lay, st)
      env = st.env
      st = emit_append(body, bind(st, x, v, lay))
      %{st | env: env}
    else
      append_slice(tm, st)
    end
  end

  defp emit_append({:letp, a, b, e, body} = tm, %{ctx: %{heap?: true}} = st) do
    if not AsmBcat.term_uses_bcat?(e, st.ctx.bcat.funs) and
         AsmBcat.pure_stream_tm?(body, st.ctx.bcat) do
      letp_emit(a, b, e, body, :append, st)
    else
      append_slice(tm, st)
    end
  end

  defp emit_append({:match, scrut, arms} = tm, st) do
    if not AsmBcat.term_uses_bcat?(scrut, st.ctx.bcat.funs) and
         Enum.all?(arms, fn {:arm, _, _, b} -> AsmBcat.pure_stream_tm?(b, st.ctx.bcat) end) do
      match_append(scrut, arms, st)
    else
      append_slice(tm, st)
    end
  end

  defp emit_append(tm, st), do: append_slice(tm, st)

  defp append_slice(tm, st) do
    {vs, st} = go_sc(tm, st)
    [vp, vn] = two(vs, "bcat piece")
    put_slice(vp, vn, st)
  end

  defp put_slice(vp, vn, st) do
    st = need(st, "muro_bytes_put")

    push(
      st,
      {:call, "muro_bytes_put", [{st.cur, {:reg, 0}}, {vp, {:reg, 1}}, {vn, {:reg, 2}}], []}
    )
  end

  defp load_cur_p(st) do
    {v, st} = fresh(st)
    st = push(st, {:op, [v], [st.cur], 0, fn [rd], [rb], [] -> ["  ldr r#{rd}, [r#{rb}]"] end})
    {v, st}
  end

  defp finish_slice(start_v, st) do
    {end_v, st} = load_cur_p(st)
    {len_v, st} = fresh(st)

    st =
      push(
        st,
        {:op, [len_v], [end_v, start_v], 0,
         fn [rd], [re, rs], [] -> ["  subs r#{rd}, r#{re}, r#{rs}"] end}
      )

    {[start_v, len_v], st}
  end

  defp emit_call_vals(f, vals, dest, rets, st) do
    sig = sig!(st, f)

    fname =
      if sig.buf != :none do
        sig.buf_label
      else
        case Map.fetch(st.ctx.names, f) do
          {:ok, name} -> name
          :error -> throw({:scope, "call of #{f} has no label"})
        end
      end

    words = Enum.flat_map(vals, &word_sources/1)
    locs = List.flatten(AsmProto.callee_locs(sig))

    if length(locs) != length(words) do
      raise "asm sel: #{f} passes #{length(words)} words, signature has #{length(locs)}"
    end

    pairs = Enum.zip(words, locs)

    # Register words first (r0-r3 and s0-s15), then one stack word
    # at a time. Each stack temporary dies at its store, before the call
    # writes the return buffer.
    {reg_args, st} =
      Enum.map_reduce(pairs, st, fn
        {src, {:reg, n}}, st ->
          {v, st} = source_virtual(src, st)
          {{v, {:reg, n}}, st}

        {src, {:sreg, k}}, st ->
          {v, st} = source_virtual_f(src, st)
          {{v, {:sreg, k}}, st}

        {_src, {:stack, _off}}, st ->
          {nil, st}
      end)

    st =
      Enum.reduce(pairs, st, fn
        {src, {:stack, off}}, st ->
          {v, st} = source_virtual(src, st)
          push(st, {:sout, v, off})

        {_src, {tag, _n}}, st when tag in [:reg, :sreg] ->
          st
      end)

    args = Enum.reject(reg_args, &is_nil/1)

    args =
      if sig.buf != :none do
        if is_nil(st.cur), do: throw({:scope, AsmBcat.non_bytes_reason()})
        [{st.cur, {:reg, if(sig.hidden, do: 1, else: 0)}} | args]
      else
        args
      end

    {args, st} =
      if sig.hidden do
        {vp, st} = hidden_ptr(dest, st)
        {[{vp, {:reg, 0}} | args], st}
      else
        if dest != nil, do: raise("asm sel: scalar call has a destination")
        {args, st}
      end

    ret_tag = if sig.hfa_ret != nil, do: :sreg, else: :reg
    ret_pairs = Enum.with_index(rets, fn v, i -> {v, {ret_tag, i}} end)
    push(st, {:call, fname, args, ret_pairs})
  end

  defp hidden_ptr({:mem, id, off, _}, st) do
    {vp, st} = fresh(st)
    {vp, push(st, {:madr, vp, id, off})}
  end

  defp hidden_ptr({:ptr, rp, 0, _}, st), do: {rp, st}

  defp hidden_ptr({:ptr, rp, word, _}, st) do
    byte = 4 * word
    {vp, st} = fresh(st)

    st =
      cond do
        byte <= 7 ->
          push(st, {:op, [vp], [rp], 0, fn [d], [s], [] -> ["  adds r#{d}, r#{s}, ##{byte}"] end})

        byte <= 255 ->
          push(
            st,
            {:op, [vp], [rp], 0,
             fn [d], [s], [] ->
               if d == s,
                 do: ["  adds r#{d}, ##{byte}"],
                 else: ["  movs r#{d}, r#{s}", "  adds r#{d}, ##{byte}"]
             end}
          )

        true ->
          push(
            st,
            {:op, [vp], [rp], 1,
             fn [d], [s], [t] ->
               AsmAlloc.load32(t, byte) ++ ["  adds r#{d}, r#{s}, r#{t}"]
             end}
          )
      end

    {vp, st}
  end

  defp fold(step, caps, z, s, dest, st) do
    sig = sig!(st, step)
    lay = sig.ret
    {aw, _, cls} = shape(lay, st)

    {cap_vals, st} =
      Enum.zip(caps, sig.params)
      |> Enum.map_reduce(st, fn {c, {_name, clay}}, st ->
        bind_val(cap_term(c), clay, st)
      end)

    {acc, st} =
      if cls == :mem do
        {nil, into(z, lay, dest, st)}
      else
        {zvs, st} = go_sc_as(z, lay, st)
        if length(zvs) != aw, do: raise("asm sel: fold acc")
        {acc, st} = fresh_for_lay(lay, st)
        {acc, copy_to(acc, zvs, st)}
      end

    {slice, st} = go_sc_as(s, :slice, st)
    [sp, sn] = two(slice, "fold slice")
    {[p, n], st} = copy_fresh([sp, sn], st)
    {byte, st} = fresh(st)
    {lloop, st} = lab(st)
    {ldone, st} = lab(st)

    st = push(st, {:label, lloop})
    st = push(st, {:cbr, [n], :eq, ldone, fn [r] -> ["  cmp r#{r}, #0"] end})

    st =
      fx(st, [byte, p, n], [p, n], [0, 1], [2, 0, 1], [0, 1, 2], [
        "  ldrb r2, [r0]",
        "  adds r0, #1",
        "  subs r1, #1"
      ])

    arg_vals =
      cap_vals ++
        [{:sc, [byte]}, {:sc, [p, n]}] ++ if(cls == :mem, do: [dest], else: [{:sc, acc}])

    st =
      cond do
        sig.hidden ->
          emit_call_vals(step, arg_vals, dest, [], st)

        sig.hfa_ret != nil and cls == :mem ->
          {rets, st} = fresh_f_n(sig.hfa_ret, st)
          st = emit_call_vals(step, arg_vals, nil, rets, st)
          store_words_at(rets, dest, 0, st)

        true ->
          emit_call_vals(step, arg_vals, nil, acc, st)
      end

    st = push(st, {:br, :al, lloop})
    st = push(st, {:label, ldone})
    if cls == :mem, do: st, else: {acc, st}
  end

  defp cap_term({_name, tm}), do: tm
  defp cap_term(tm), do: tm

  # -- match --------------------------------------------------------------

  defp match_sc_as(s, arms, lay, st) do
    env = st.env
    {vs, st} = match_on(s, arms, {:sc, lay}, st)
    {vs, %{st | env: env}}
  end

  defp match_into({:match, s, arms}, lay, dest, st), do: match_on(s, arms, {:into, lay, dest}, st)

  defp match_append(s, arms, st) do
    env = st.env
    st = match_on(s, arms, :append, st)
    %{st | env: env}
  end

  defp match_on(_s, [], _mode, _st), do: throw({:scope, "match has no arms"})

  defp match_on(s, arms, mode, st) do
    case AsmProto.resolve_scrut_lay(lay_of(s, st), arms, st.ctx) do
      :wbool ->
        {sv, st} = go_sc_as(s, :wbool, st)
        [tag] = one_list(sv, "wbool")
        dispatch(tag, arms, &wbool_index/1, mode, st)

      {:opt, _} = olay ->
        case shape(olay, st) do
          {2, _, :r2} ->
            {vs, st} = go_sc_as(s, olay, st)
            [tag, payload] = two(vs, "opt")
            play = opt_payload(olay)

            {pval, st} =
              if class(play, st) == :s1 do
                {fv, st} = fresh_f(st)
                {{:sc, [fv]}, push(st, {:mov, fv, payload})}
              else
                {{:sc, [payload]}, st}
              end

            st = bind_wsome(st, arms, pval, play)
            dispatch(tag, arms, &opt_index/1, mode, st)

          {4, 8, :mem} ->
            {val, st} = go(s, st)
            {tag, st} = source_virtual(word_at(val, 0), st)
            play = opt_payload(olay)
            poff = AsmProto.opt_payload_off(olay, st.ctx)
            st = bind_wsome(st, arms, slice_view(val, poff, words(play, st)), play)
            dispatch(tag, arms, &opt_index/1, mode, st)
        end

      :nat ->
        nat_match(s, arms, mode, st)

      {:data, name} ->
        case Map.get(st.ctx.reps, name) do
          {:enum, _} ->
            {sv, st} = go_sc_as(s, {:data, name}, st)
            [tag] = one_list(sv, "enum")
            dispatch(tag, arms, &enum_index(st.ctx, name, &1), mode, st)

          {:boxed, ctors} when st.ctx.heap? ->
            boxed_match(s, arms, name, ctors, mode, st)

          {kind, [{ctor, _}]} when kind in [:value, :boxed] ->
            struct_match(s, arms, name, ctor, mode, st)

          _ ->
            throw({:scope, "match on #{name} has no protocol layout"})
        end

      lay ->
        throw({:scope, "match on #{AsmScope.layout_name(lay)} has no Cortex-M0 lowering"})
    end
  end

  defp boxed_match(s, arms, name, [{ctor, _}], mode, st) do
    case arms do
      [{:arm, ^ctor, bs, body}] ->
        {sv, st} = go_sc_as(s, {:data, name}, st)
        [ptr_v] = one_list(sv, "boxed")
        env = st.env
        st = bind_boxed_arm(name, ctor, bs, body, ptr_v, st)

        case arm_body(body, mode, st) do
          {vs, st} -> {vs, %{st | env: env}}
          st -> %{st | env: env}
        end

      _ ->
        throw({:scope, "match on #{name} is not one constructor arm"})
    end
  end

  defp boxed_match(s, arms, name, _ctors, mode, st) do
    {sv, st} = go_sc_as(s, {:data, name}, st)
    [ptr_v] = one_list(sv, "boxed")
    {tag, st} = source_virtual({:ptr, ptr_v, 0}, st)
    idx = fn {:arm, c, _bs, _} -> AsmProto.boxed_ctor_index(st.ctx, name, c) end
    {init, [last]} = Enum.split(arms, -1)

    if init == [] do
      {:arm, ctor, bs, body} = last
      env = st.env
      st = bind_boxed_arm(name, ctor, bs, body, ptr_v, st)

      case arm_body(body, mode, st) do
        {vs, st} -> {vs, %{st | env: env}}
        st -> %{st | env: env}
      end
    else
      {ljoin, st} = lab(st)
      {st, phi} = phi_of(mode, st)

      {labelled, st} =
        Enum.map_reduce(init, st, fn arm, st ->
          i = idx.(arm)
          {lab, st} = lab(st)
          st = push(st, {:cbr, [tag], :eq, lab, fn [r] -> ["  cmp r#{r}, ##{i}"] end})
          {{lab, arm}, st}
        end)

      st = boxed_arm_join(last, name, ptr_v, mode, phi, st)
      st = push(st, {:br, :al, ljoin})

      st =
        Enum.reduce(labelled, st, fn {lab, arm}, st ->
          st = push(st, {:label, lab})
          st = boxed_arm_join(arm, name, ptr_v, mode, phi, st)
          push(st, {:br, :al, ljoin})
        end)

      st = push(st, {:label, ljoin})
      finish_dispatch(mode, phi, st)
    end
  end

  defp boxed_arm_join({:arm, ctor, bs, body} = arm, name, ptr_v, mode, phi, st) do
    env = st.env
    st = bind_boxed_arm(name, ctor, bs, body, ptr_v, st)
    st = arm_join(arm, mode, phi, st)
    %{st | env: env}
  end

  defp bind_boxed_arm(name, ctor, bs, body, ptr_v, st) do
    {_tag, placed, _total} = AsmProto.boxed_ctor_layout(name, ctor, st.ctx)

    if length(bs) != length(placed) do
      throw({:scope, "match on #{name} does not bind every field"})
    end

    pairs = Enum.zip(bs, placed)

    pairs
    |> Enum.with_index()
    |> Enum.reduce(st, fn {{b, {_f, flay, foff, fw}}, idx}, st ->
      later = pairs |> Enum.drop(idx + 1) |> Enum.map(&elem(&1, 0))

      if b not in later and AsmProto.uses_var?(body, b) do
        if class(flay, st) == :mem do
          bind(st, b, {:ptr, ptr_v, foff, fw}, flay)
        else
          {vs, st} = materialize_words_as({:ptr, ptr_v, foff, fw}, flay, st)
          bind(st, b, {:sc, vs}, flay)
        end
      else
        st
      end
    end)
  end

  # zero, then suc. The tag is the OR of both words. The predecessor
  # is computed on both paths and bound only in the suc arm. `beq`
  # reaches only a nearby label, so the zero arm is a jump.
  defp nat_match(scrut, [{:arm, "zero", [], zbody}, {:arm, "suc", [pred], sbody}], mode, st) do
    {vs, st} = go_sc_as(scrut, :nat, st)
    [lo, hi] = two(vs, "nat")
    {tag, st} = fresh(st)
    st = fx(st, [tag], [lo, hi], [0, 1], [0], [0, 1], ["  orrs r0, r1"])
    {plo, st} = fresh(st)
    {ph, st} = fresh(st)

    st =
      fx(st, [plo, ph], [lo, hi], [0, 1], [0, 1], [0, 1, 2], [
        "  movs r2, #0",
        "  subs r0, r0, #1",
        "  sbcs r1, r1, r2"
      ])

    env = st.env
    {lzero, st} = lab(st)
    {ljoin, st} = lab(st)
    {st, phi} = phi_of(mode, st)
    st = push(st, {:cbr, [tag], :eq, lzero, fn [r] -> ["  cmp r#{r}, #0"] end})
    st = bind(st, pred, {:sc, [plo, ph]}, :nat)
    st = arm_join({:arm, "suc", [pred], sbody}, mode, phi, st)
    st = %{st | env: env}
    st = push(st, {:br, :al, ljoin})
    st = push(st, {:label, lzero})
    st = arm_join({:arm, "zero", [], zbody}, mode, phi, st)
    st = push(st, {:br, :al, ljoin})
    st = push(st, {:label, ljoin})
    finish_dispatch(mode, phi, st)
  end

  defp nat_match(_scrut, _arms, _mode, _st),
    do: throw({:scope, "match on Nat is not zero then suc"})

  defp struct_match(s, [{:arm, ctor, bs, body}], name, ctor, mode, st) do
    {fields, _, _} = AsmProto.struct_of(name, st.ctx)

    if length(bs) != length(fields),
      do: throw({:scope, "match on #{name} does not bind every field"})

    {val, st} = go(s, st)
    st = bind_fields(st, val, bs, fields)
    arm_body(body, mode, st)
  end

  defp struct_match(_s, _arms, name, _ctor, _mode, _st),
    do: throw({:scope, "match on #{name} is not one constructor arm"})

  defp bind_fields(st, {:sc, [v]}, [b], [{_, flay, 0}]) do
    bind(st, b, {:sc, [v]}, flay)
  end

  defp bind_fields(st, val, bs, fields) when is_tuple(val) do
    if view?(val) do
      Enum.reduce(Enum.zip(bs, fields), st, fn {b, {_, flay, foff}}, st ->
        bind(st, b, slice_view(val, foff, words(flay, st)), flay)
      end)
    else
      raise "asm sel: fields #{inspect(val)}"
    end
  end

  defp bind_wsome(st, arms, val, play) do
    case Enum.find(arms, &match?({:arm, "wsome", [_], _}, &1)) do
      {:arm, "wsome", [b], _} -> bind(st, b, val, play)
      _ -> st
    end
  end

  defp dispatch(tag, arms, idx, mode, st) do
    {init, [last]} = Enum.split(arms, -1)

    if init == [] do
      arm_body(elem(last, 3), mode, st)
    else
      {ljoin, st} = lab(st)
      phi = phi_of(mode, st)
      {st, phi} = phi

      {labelled, st} =
        Enum.map_reduce(init, st, fn arm, st ->
          i = idx.(arm)
          {lab, st} = lab(st)
          st = push(st, {:cbr, [tag], :eq, lab, fn [r] -> ["  cmp r#{r}, ##{i}"] end})
          {{lab, arm}, st}
        end)

      st = arm_join(last, mode, phi, st)
      st = push(st, {:br, :al, ljoin})

      st =
        Enum.reduce(labelled, st, fn {lab, arm}, st ->
          st = push(st, {:label, lab})
          st = arm_join(arm, mode, phi, st)
          push(st, {:br, :al, ljoin})
        end)

      st = push(st, {:label, ljoin})
      finish_dispatch(mode, phi, st)
    end
  end

  defp phi_of({:sc, lay}, st) do
    {phi, st} = fresh_for_lay(lay, st)
    {st, phi}
  end

  defp phi_of({:into, _, _}, st), do: {st, nil}
  defp phi_of(:append, st), do: {st, nil}

  defp arm_join({:arm, _, _, body}, mode, phi, st) do
    case mode do
      {:sc, want_lay} ->
        {vs, st} = go_sc_as(body, want_lay, st)
        copy_to(phi, vs, st)

      {:into, lay, dest} ->
        _ = phi
        into(body, lay, dest, st)

      :append ->
        _ = phi
        emit_append(body, st)
    end
  end

  defp arm_body(body, {:sc, want_lay}, st), do: go_sc_as(body, want_lay, st)
  defp arm_body(body, {:into, lay, dest}, st), do: into(body, lay, dest, st)
  defp arm_body(body, :append, st), do: emit_append(body, st)

  defp finish_dispatch({:sc, _}, phi, st), do: {phi, st}
  defp finish_dispatch({:into, _, _}, _phi, st), do: st
  defp finish_dispatch(:append, _phi, st), do: st

  defp wbool_index({:arm, "wfalse", [], _}), do: 0
  defp wbool_index({:arm, "wtrue", [], _}), do: 1
  defp wbool_index(_), do: throw({:scope, "match arm is not a constructor of the scrutinee"})

  defp opt_index({:arm, "wnone", [], _}), do: 0
  defp opt_index({:arm, "wsome", [_], _}), do: 1
  defp opt_index(_), do: throw({:scope, "match arm is not a constructor of the scrutinee"})

  defp enum_index(ctx, data, {:arm, c, [], _}), do: AsmProto.ctor_index(ctx, data, c)
  defp enum_index(_, _, _), do: throw({:scope, "match arm is not a constructor of the scrutinee"})

  defp opt_payload({:opt, :opaque}), do: :u8
  defp opt_payload({:opt, p}), do: p

  # -- casts and shifts ---------------------------------------------------

  defp cast_sc(src, :u8, va, st) when src in [:u8] do
    copy_fresh(one_list(va, "cast"), st)
  end

  defp cast_sc(src, :u8, va, st) when src in [:u32, :u64, :i64] do
    [lo | _] = va
    {d, st} = fresh(st)
    {[d], fx(st, [d], [lo], [0], [0], [0], ["  uxtb r0, r0"])}
  end

  defp cast_sc(:opaque, :u8, va, %{ctx: %{heap?: true}} = st) do
    [lo, _hi] = two(va, "cast")
    {d, st} = fresh(st)
    {[d], fx(st, [d], [lo], [0], [0], [0], ["  uxtb r0, r0"])}
  end

  defp cast_sc(src, :u32, va, st) when src in [:u8, :u32] do
    copy_fresh(one_list(va, "cast"), st)
  end

  defp cast_sc(src, :u32, [lo, _hi], st) when src in [:u64, :i64], do: copy_fresh([lo], st)

  defp cast_sc(:opaque, :u32, va, %{ctx: %{heap?: true}} = st) do
    [lo, _hi] = two(va, "cast")
    copy_fresh([lo], st)
  end

  defp cast_sc(src, dest, va, st) when src in [:u8, :u32] and dest in [:u64, :i64] do
    {[lo], st} = copy_fresh(one_list(va, "cast"), st)
    {hi, st} = imm(0, st)
    {[lo, hi], st}
  end

  defp cast_sc(src, dest, va, st) when src in [:u64, :i64] and dest in [:u64, :i64] do
    copy_fresh(two(va, "cast"), st)
  end

  defp cast_sc(:opaque, dest, va, %{ctx: %{heap?: true}} = st) when dest in [:u64, :i64] do
    copy_fresh(two(va, "cast"), st)
  end

  defp cast_sc(src, k, _va, _st), do: throw({:scope, AsmScope.cast_reason(src, k)})

  defp shift_sc(:i64, :shr, s, va, st), do: ashr_sc(s, va, st)

  defp shift_sc(k, op, s, va, st) do
    bits = if k == :u8, do: 8, else: if(k == :u32, do: 32, else: 64)
    w = if k in [:u64, :i64], do: 2, else: 1
    if length(va) != w, do: raise("asm sel: shift width")

    cond do
      s == 0 -> copy_fresh(va, st)
      s >= bits -> zeros(w, st)
      k in [:u64, :i64] -> shift64(op, s, va, st)
      true -> shift_word(k, op, s, va, st)
    end
  end

  defp ashr_sc(s, va, st) do
    if length(va) != 2, do: raise("asm sel: shift width")
    lines = AsmProto.ashr64(s)

    if lines == [] do
      copy_fresh(va, st)
    else
      {ds, st} = fresh_n(2, st)
      {ds, fx(st, ds, va, [0, 1], [0, 1], [0, 1, 2, 3], lines)}
    end
  end

  defp shift_word(k, op, s, [v], st) do
    narrow = if k == :u8 and op == :shl, do: ["  uxtb r0, r0"], else: []

    lines =
      if op == :shl do
        ["  lsls r0, r0, ##{s}"] ++ narrow
      else
        ["  lsrs r0, r0, ##{s}"]
      end

    {d, st} = fresh(st)
    {[d], fx(st, [d], [v], [0], [0], [0], lines)}
  end

  defp shift64(op, s, [lo, hi], st) do
    lines =
      case {op, s} do
        {:shl, s} when s < 32 ->
          [
            "  lsls r1, r1, ##{s}",
            "  lsrs r2, r0, ##{32 - s}",
            "  orrs r1, r2",
            "  lsls r0, r0, ##{s}"
          ]

        {:shl, 32} ->
          ["  movs r1, r0", "  movs r0, #0"]

        {:shl, s} ->
          ["  lsls r1, r0, ##{s - 32}", "  movs r0, #0"]

        {:shr, s} when s < 32 ->
          [
            "  lsrs r0, r0, ##{s}",
            "  lsls r2, r1, ##{32 - s}",
            "  orrs r0, r2",
            "  lsrs r1, r1, ##{s}"
          ]

        {:shr, 32} ->
          ["  movs r0, r1", "  movs r1, #0"]

        {:shr, s} ->
          ["  lsrs r0, r1, ##{s - 32}", "  movs r1, #0"]
      end

    clobber = if Enum.any?(lines, &String.contains?(&1, "r2")), do: [0, 1, 2], else: [0, 1]
    {ds, st} = fresh_n(2, st)
    {ds, fx(st, ds, [lo, hi], [0, 1], [0, 1], clobber, lines)}
  end

  defp word_lines(k, op) do
    w = if k in [:u64, :i64], do: 2, else: 1
    narrow = if k == :u8, do: ["  uxtb r0, r0"], else: []

    case {op, w} do
      {:add, 1} ->
        {["  adds r0, r0, r2"] ++ narrow, 1}

      {:add, 2} ->
        {["  adds r0, r0, r2", "  adcs r1, r1, r3"], 2}

      {:sub, 1} ->
        {["  subs r0, r0, r2"] ++ narrow, 1}

      {:sub, 2} ->
        {["  subs r0, r0, r2", "  sbcs r1, r1, r3"], 2}

      {:mul, 1} ->
        {["  muls r0, r2, r0"] ++ narrow, 1}

      {:and, 1} ->
        {["  ands r0, r2"], 1}

      {:and, 2} ->
        {["  ands r0, r2", "  ands r1, r3"], 2}

      {:or, 1} ->
        {["  orrs r0, r2"], 1}

      {:or, 2} ->
        {["  orrs r0, r2", "  orrs r1, r3"], 2}

      {:xor, 1} ->
        {["  eors r0, r2"], 1}

      {:xor, 2} ->
        {["  eors r0, r2", "  eors r1, r3"], 2}

      {:eq, 1} ->
        {["  subs r0, r0, r2"] ++ is_zero(), 1}

      {:eq, 2} ->
        {["  eors r0, r2", "  eors r1, r3", "  orrs r0, r1"] ++ is_zero(), 1}

      {:lt, 1} ->
        {["  cmp r0, r2"] ++ carry() ++ ["  movs r1, #1", "  eors r0, r1"], 1}

      {:lt, 2} ->
        {["  subs r0, r0, r2", "  sbcs r1, r1, r3"] ++
           carry() ++ ["  movs r1, #1", "  eors r0, r1"], 1}

      {:le, 1} ->
        {["  cmp r2, r0"] ++ carry(), 1}

      {:le, 2} ->
        {["  subs r2, r2, r0", "  sbcs r3, r3, r1"] ++ carry(), 1}
    end
  end

  defp is_zero, do: ["  negs r1, r0"] ++ carry()
  defp carry, do: ["  movs r0, #0", "  adcs r0, r0"]

  # -- frame memory -------------------------------------------------------

  defp alloc_mem(st, words, align) do
    id = length(st.mems)
    mem = %{id: id, words: words, align: align}
    {id, %{st | mems: [mem | st.mems]}}
  end

  defp view?({:mem, _, _, _}), do: true
  defp view?({:parts, _}), do: true
  defp view?({:ptr, _, _, _}), do: true
  defp view?(_), do: false

  defp width({:sc, vs}), do: length(vs)
  defp width({:parts, srcs}), do: length(srcs)
  defp width({:mem, _, _, w}), do: w
  defp width({:ptr, _, _, w}), do: w

  defp slice_view({:mem, id, base, _}, off, w), do: {:mem, id, base + off, w}
  defp slice_view({:parts, srcs}, off, w), do: {:parts, Enum.slice(srcs, off, w)}
  defp slice_view({:ptr, rp, base, _}, off, w), do: {:ptr, rp, base + off, w}
  defp slice_view({:sc, vs}, off, w), do: {:sc, Enum.slice(vs, off, w)}

  defp word_sources(val), do: Enum.map(0..(width(val) - 1)//1, &word_at(val, &1))

  defp word_at({:sc, vs}, i), do: {:v, Enum.at(vs, i)}
  defp word_at({:parts, srcs}, i), do: Enum.at(srcs, i)
  defp word_at({:mem, id, off, _}, i), do: {:mem, id, off + i}
  defp word_at({:ptr, rp, off, _}, i), do: {:ptr, rp, off + i}

  defp materialize_words({:sc, vs}, st), do: {vs, st}

  defp materialize_words(val, st) do
    Enum.reduce(0..(width(val) - 1)//1, {[], st}, fn i, {vs, st} ->
      {v, st} = source_virtual(word_at(val, i), st)
      {vs ++ [v], st}
    end)
  end

  defp materialize_words_as(val, lay, st) do
    if class(lay, st) == :s1 do
      [src] = word_sources(val)
      {fv, st} = source_virtual_f(src, st)
      {[fv], st}
    else
      materialize_words(val, st)
    end
  end

  defp source_virtual_f({:v, v}, st) do
    if MapSet.member?(st.fvars, v) do
      {v, st}
    else
      {fv, st} = fresh_f(st)
      {fv, push(st, {:mov, fv, v})}
    end
  end

  defp source_virtual_f({:in, off}, st) do
    {fv, st} = fresh_f(st)
    {fv, push(st, {:bind, fv, {:in, off}})}
  end

  defp source_virtual_f({:mem, id, word}, st) do
    {fv, st} = fresh_f(st)
    {fv, push(st, {:mldr, fv, id, word})}
  end

  defp source_virtual_f({:ptr, rp, word}, st) do
    {fv, st} = fresh_f(st)
    off = 4 * word

    st =
      if off <= 1020 do
        push(
          st,
          {:fop, [fv], [], [], [rp], 0,
           fn [sd], [], [], [rb], [] -> ["  vldr.32 s#{sd}, [r#{rb}, ##{off}]"] end}
        )
      else
        push(
          st,
          {:fop, [fv], [], [], [rp], 1,
           fn [sd], [], [], [rb], [t] ->
             AsmAlloc.load32(t, off) ++
               ["  adds r#{t}, r#{t}, r#{rb}", "  vldr.32 s#{sd}, [r#{t}]"]
           end}
        )
      end

    {fv, st}
  end

  defp source_virtual({:v, v}, st), do: {v, st}

  defp source_virtual({:in, off}, st) do
    {v, st} = fresh(st)
    {v, push(st, {:bind, v, {:in, off}})}
  end

  defp source_virtual({:mem, id, word}, st) do
    {v, st} = fresh(st)
    {v, push(st, {:mldr, v, id, word})}
  end

  defp source_virtual({:ptr, rp, word}, st) do
    {v, st} = fresh(st)
    off = 4 * word

    st =
      if off <= 124 do
        push(
          st,
          {:op, [v], [rp], 0, fn [rd], [rb], [] -> ["  ldr r#{rd}, [r#{rb}, ##{off}]"] end}
        )
      else
        push(
          st,
          {:op, [v], [rp], 1,
           fn [rd], [rb], [t] ->
             AsmAlloc.load32(t, off) ++ ["  adds r#{t}, r#{t}, r#{rb}", "  ldr r#{rd}, [r#{t}]"]
           end}
        )
      end

    {v, st}
  end

  defp store_words_at(vs, dest, foff, st) do
    vs
    |> Enum.with_index()
    |> Enum.reduce(st, fn {v, i}, st -> store_word(dest, foff + i, v, st) end)
  end

  defp store_word({:mem, id, off, _}, i, v, st), do: push(st, {:mstr, v, id, off + i})
  defp store_word({:ptr, rp, base, _}, i, v, st), do: store_through(st, v, rp, 4 * (base + i))

  defp copy_val(src, dest, st) do
    if same_view?(src, dest) do
      st
    else
      if width(src) != width(dest), do: raise("asm sel: copy width")

      Enum.reduce(0..(width(src) - 1)//1, st, fn i, st ->
        {v, st} = source_virtual(word_at(src, i), st)
        store_word(dest, i, v, st)
      end)
    end
  end

  defp same_view?({:mem, id, off, w}, {:mem, id, off, w}), do: true
  defp same_view?({:ptr, rp, off, w}, {:ptr, rp, off, w}), do: true
  defp same_view?(_, _), do: false

  # -- layouts ------------------------------------------------------------

  defp lay_of(:ze, _st), do: :nat
  defp lay_of({:nat, n}, _st) when is_integer(n) and n >= 0, do: :nat
  defp lay_of({:su, _}, _st), do: :nat
  defp lay_of({:nchk, :compare, _, _}, _st), do: {:data, "Ordering"}
  defp lay_of({:nchk, op, _, _}, _st) when op in [:plus, :times, :max, :min, :minus], do: :nat
  defp lay_of({:wrd, _, :ton, _}, _st), do: :nat
  defp lay_of({:var, x}, st), do: elem(lookup!(st, x), 1)
  defp lay_of({:wrd, _, op, _}, _st) when op in [true, false, :eq, :lt, :le], do: :wbool
  defp lay_of({:wrd, _, {:lit, k, _}, []}, _st), do: k
  defp lay_of({:wrd, _, {:cast, k}, _}, _st), do: k
  defp lay_of({:wrd, _, {:of, k}, _}, _st), do: k
  defp lay_of({:wrd, k, :some, _}, _st), do: {:opt, k}
  defp lay_of({:wrd, _, :none, _}, _st), do: {:opt, :opaque}

  defp lay_of({:wrd, k, op, _}, _st)
       when k in [:u8, :u32, :u64] and op in [:div, :rem],
       do: {:opt, k}

  defp lay_of({:wrd, :i64, op, _}, _st)
       when op in [:div, :rem, :cadd, :csub, :cmul],
       do: {:opt, :i64}

  defp lay_of({:wrd, k, op, _}, _st)
       when op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr],
       do: k

  defp lay_of({:f32, op, _}, _st) when op in [:flt, :fle], do: :wbool
  defp lay_of({:f32, _, _}, _st), do: :f32

  defp lay_of({:con, d, _c, _}, _st), do: {:data, d}

  defp lay_of({:pair, a, b}, %{ctx: %{heap?: true}} = st),
    do: {:pair, lay_of(a, st), lay_of(b, st)}

  defp lay_of({:letp, a, b, e, body}, %{ctx: %{heap?: true}} = st) do
    {la, lb} =
      case lay_of(e, st) do
        {:pair, x, y} -> {x, y}
        :opaque -> {:opaque, :opaque}
        _ -> throw({:scope, "let of a non-pair"})
      end

    lay_of(body, st |> bind(a, {:sc, []}, la) |> bind(b, {:sc, []}, lb))
  end

  defp lay_of({:call, f, _}, st), do: sig!(st, f).ret
  defp lay_of({:bfold, step, _, _, _}, st), do: sig!(st, step).ret
  defp lay_of({:let, x, l, _g, _v, b}, st), do: lay_of(b, bind(st, x, {:sc, []}, l))
  defp lay_of({:blen, _}, _st), do: :u64
  defp lay_of({:bget, _, _}, _st), do: {:opt, :u8}
  defp lay_of({:beq, _, _}, _st), do: :wbool
  defp lay_of({:byt, _}, _st), do: :slice
  defp lay_of({t, _, _}, _st) when t in [:bcat, :btil, :baft], do: :slice
  defp lay_of({:bsub, _, _, _}, _st), do: :slice

  defp lay_of({:match, s, arms}, st) do
    slay = AsmProto.resolve_scrut_lay(lay_of(s, st), arms, st.ctx)

    arms
    |> Enum.map(fn {:arm, c, bs, body} -> lay_of(body, bind_arm(st, slay, c, bs)) end)
    |> AsmProto.join_lays()
  end

  defp lay_of(tm, _st), do: throw({:scope, AsmScope.term(tm)})

  defp bind_arm(st, :nat, "suc", [b]), do: bind(st, b, {:sc, []}, :nat)
  defp bind_arm(st, {:opt, _} = olay, "wsome", [b]), do: bind(st, b, {:sc, []}, opt_payload(olay))

  defp bind_arm(st, {:data, name}, c, bs) when bs != [] do
    if AsmProto.heap_boxed?({:data, name}, st.ctx) do
      {_tag, placed, _total} = AsmProto.boxed_ctor_layout(name, c, st.ctx)

      Enum.reduce(Enum.zip(bs, placed), st, fn {b, {_f, flay, _off, _w}}, st ->
        bind(st, b, {:sc, []}, flay)
      end)
    else
      {fields, _, _} = AsmProto.struct_of(name, st.ctx)

      Enum.reduce(Enum.zip(bs, fields), st, fn {b, {_f, flay, _}}, st ->
        bind(st, b, {:sc, []}, flay)
      end)
    end
  end

  defp bind_arm(st, _lay, _c, _bs), do: st

  defp shape(lay, st), do: AsmProto.shape(lay, st.ctx)
  defp words(lay, st), do: elem(shape(lay, st), 0)
  defp class(lay, st), do: elem(shape(lay, st), 2)

  defp sig!(st, f) do
    case Map.fetch(st.ctx.sigs, f) do
      {:ok, sig} -> sig
      :error -> throw({:scope, {:call, f}})
    end
  end

  defp check_val({:sc, vs}, lay, st) do
    if class(lay, st) == :mem, do: raise("asm sel: scalar value of a composite")
    if length(vs) != words(lay, st), do: raise("asm sel: value width")
  end

  # A composite that is already a view is that view. Building a fresh
  # composite still needs a frame region. The annotation wins when it
  # is a composite. `wnone` alone is the two-word opaque option, which
  # is narrower than `Opt U64` or `Opt I64`.
  defp bind_val({:var, x}, lay, st) do
    if class(lay, st) == :mem do
      {val, have} = lookup!(st, x)

      if view?(val) and width(val) == words(lay, st) and words(have, st) == words(lay, st) do
        {val, st}
      else
        fresh_mem({:var, x}, lay, st)
      end
    else
      {vs, st} = go_sc_as({:var, x}, lay, st)
      v = {:sc, vs}
      check_val(v, lay, st)
      {v, st}
    end
  end

  defp bind_val(val, lay, st) do
    if class(lay, st) == :mem do
      fresh_mem(val, lay, st)
    else
      {vs, st} = go_sc_as(val, lay, st)
      v = {:sc, vs}
      check_val(v, lay, st)
      {v, st}
    end
  end

  defp fresh_mem(val, lay, st) do
    {w, align, :mem} = shape(lay, st)
    {id, st} = alloc_mem(st, w, align)
    dest = {:mem, id, 0, w}
    {dest, into(val, lay, dest, st)}
  end

  defp out_area(body, ctx) do
    body
    |> callees([])
    |> Enum.map(fn f ->
      case Map.fetch(ctx.sigs, f) do
        {:ok, sig} -> AsmProto.callee_stack(sig)
        :error -> throw({:scope, {:call, f}})
      end
    end)
    |> Enum.max(fn -> 0 end)
  end

  defp callees({:call, f, args}, acc), do: callees(args, [f | acc])
  defp callees({:bfold, step, caps, z, s}, acc), do: callees([caps, z, s], [step | acc])
  defp callees(t, acc) when is_tuple(t), do: callees(Tuple.to_list(t), acc)
  defp callees(l, acc) when is_list(l), do: Enum.reduce(l, acc, &callees/2)
  defp callees(_, acc), do: acc

  # -- small emitters -----------------------------------------------------

  defp fx(st, defs, uses, in_regs, out_regs, clobber, lines) do
    if length(defs) != length(out_regs) or length(uses) != length(in_regs) do
      raise "asm sel: fixed sequence arity"
    end

    unless Enum.all?(in_regs, &(&1 in clobber)),
      do: raise("asm sel: fixed input is not clobbered")

    push(st, {:fx, defs, uses, in_regs, out_regs, clobber, lines})
  end

  defp imm(n, st) do
    {v, st} = fresh(st)
    {v, push(st, {:op, [v], [], 0, fn [rd], [], [] -> AsmAlloc.load32(rd, n &&& 0xFFFFFFFF) end})}
  end

  defp zeros(w, st) do
    Enum.reduce(1..w, {[], st}, fn _, {vs, st} ->
      {v, st} = imm(0, st)
      {vs ++ [v], st}
    end)
  end

  defp copy_to(dsts, srcs, st) do
    if length(dsts) != length(srcs),
      do: raise("asm sel: copy width #{length(dsts)} != #{length(srcs)}")

    Enum.reduce(Enum.zip(dsts, srcs), st, fn {d, s}, st ->
      if MapSet.member?(st.fvars, d) or MapSet.member?(st.fvars, s) do
        push(st, {:mov, d, s})
      else
        push(
          st,
          {:op, [d], [s], 0,
           fn [rd], [rs], [] ->
             if rd == rs, do: [], else: [AsmAlloc.mov_rr(rd, rs)]
           end}
        )
      end
    end)
  end

  defp movw_movt(rt, bits) do
    u = bits &&& 0xFFFFFFFF
    lo = u &&& 0xFFFF
    hi = u >>> 16 &&& 0xFFFF

    cond do
      u == 0 ->
        ["  movs r#{rt}, #0"]

      hi == 0 ->
        ["  movw r#{rt}, #0x#{Integer.to_string(lo, 16)}"]

      true ->
        [
          "  movw r#{rt}, #0x#{Integer.to_string(lo, 16)}",
          "  movt r#{rt}, #0x#{Integer.to_string(hi, 16)}"
        ]
    end
  end

  defp copy_fresh(vs, st) do
    {ds, st} = fresh_n(length(vs), st)
    {ds, copy_to(ds, vs, st)}
  end

  defp one_list(vs, what) do
    if length(vs) != 1, do: raise("asm sel: #{what}")
    vs
  end

  defp two(vs, what) do
    case vs do
      [_, _] -> vs
      _ -> raise "asm sel: #{what} is #{length(vs)} words"
    end
  end

  defp pool_reg(st, symbol) do
    {v, st} = fresh(st)
    {[lw, lj], st} = elabs(st, 2)
    {v, push(st, {:op, [v], [], 0, fn [rd], [], [] -> pool_lines(rd, symbol, lw, lj) end})}
  end

  defp pool_lines(reg, symbol, lw, lj) do
    [
      "  ldr r#{reg}, #{lw}",
      "  b #{lj}",
      "  .align 2",
      "#{lw}:",
      "  .word #{symbol}",
      "#{lj}:"
    ]
  end

  defp fresh(st), do: {st.v, %{st | v: st.v + 1}}

  defp fresh_f(st), do: {st.v, %{st | v: st.v + 1, fvars: MapSet.put(st.fvars, st.v)}}

  defp fresh_f_n(0, st), do: {[], st}

  defp fresh_f_n(n, st) when n > 0 do
    Enum.reduce(1..n, {[], st}, fn _, {vs, st} ->
      {v, st} = fresh_f(st)
      {vs ++ [v], st}
    end)
  end

  defp fresh_for_lay(lay, st) do
    if class(lay, st) == :s1 do
      {v, st} = fresh_f(st)
      {[v], st}
    else
      fresh_n(words(lay, st), st)
    end
  end

  defp fresh_n(0, st), do: {[], st}

  defp fresh_n(n, st) when n > 0 do
    Enum.reduce(1..n, {[], st}, fn _, {vs, st} ->
      {v, st} = fresh(st)
      {vs ++ [v], st}
    end)
  end

  defp lab(st), do: {"#{st.prefix}#{st.nlab}", %{st | nlab: st.nlab + 1}}

  # One symbol per byte string, shared by every function and every
  # object. The section is a COMDAT group so two images that emit the
  # same literal keep a single copy, and an unreferenced literal drops.
  defp rod_put(st, bin) do
    case Enum.find(st.rod, fn {_lab, have} -> have == bin end) do
      {lab, _} ->
        {lab, st}

      nil ->
        lab = rod_sym(bin)

        if Enum.any?(st.rod, fn {have, _} -> have == lab end) do
          raise "asm rodata label collision #{lab}"
        else
          {lab, %{st | rod: [{lab, bin} | st.rod]}}
        end
    end
  end

  defp rod_sym(bin) do
    digest =
      :crypto.hash(:sha256, bin)
      |> Base.encode16(case: :lower)

    "muro_b_#{digest}"
  end

  defp elabs(st, k) do
    labels = Enum.map(0..(k - 1), &"#{st.prefix}e#{st.elab + &1}")
    {labels, %{st | elab: st.elab + k}}
  end

  defp push(st, op), do: %{st | ops: [op | st.ops]}
  defp need(st, helper), do: %{st | used: MapSet.put(st.used, helper)}

  defp nullary_put(st, sym, tag) do
    if Enum.any?(st.nullary, fn {s, _} -> s == sym end) do
      st
    else
      %{st | nullary: [{sym, tag} | st.nullary]}
    end
  end

  defp bind(st, x, val, lay), do: %{st | env: Map.put(st.env, x, {val, lay})}

  defp lookup!(st, x) do
    case Map.fetch(st.env, x) do
      {:ok, v} -> v
      :error -> throw({:scope, "unbound variable #{x}"})
    end
  end

  defp tag_of(tm) when is_tuple(tm), do: elem(tm, 0)
  defp tag_of(tm), do: tm
end
