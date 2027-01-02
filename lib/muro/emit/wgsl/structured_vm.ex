defmodule Muro.Emit.Wgsl.StructuredVm do
  @moduledoc false

  # Compact bytecode VM lowering for large structured WGSL compute kernels.
  #
  # GPU shader compilers (including Mesa NIR / Lavapipe / llvmpipe, Intel, and
  # Metal backends) exhaustively inline all WGSL helper functions into `main()`.
  # For deep multi-function structured books (such as Q40 HalfCheetah dynamics),
  # exhaustive inlining expands a ~5k-line WGSL module into >55k lines and
  # >170k SPIR-V instructions, causing multi-minute LLVM JIT compilation and
  # multi-gigabyte memory blowups on software Vulkan devices (llvmpipe).
  #
  # When `Muro.Emit.Wgsl.Structured` detects that a validated structured kernel
  # exceeds the direct-inlining threshold, this module compiles the exact same
  # erased Muro kernel into:
  #   1. A read-only storage-buffer bytecode table (`var<storage, read> muro_bc`)
  #      storing each helper function once, regardless of call-site fan-in, so
  #      neither Mesa NIR nor LLVM compiles a giant per-thread private array.
  #   2. A bounded set of automatically promoted sp-free native WGSL leaf
  #      functions (value ops, indexed arena accessors, and in-place arena
  #      mutators) dispatched through a single `muro_vm_leaf` call site so hot
  #      inner loops and multi-limb arithmetic run at native GPU/SIMD speed
  #      without blowing up shader compile time.
  #   3. A compact, resumable frame-addressed VM loop over the per-thread
  #      `muro_arena` buffer with by-reference 1-word `u32` arena pointer
  #      passing for large (`arena_ty?`) values, zero-copy affine indexed arena
  #      projections, fail-closed provenance-checked in-place updates, bounded
  #      per-submission step budgets (`muro_vm_status`) so long rollouts split
  #      across submissions without hitting GPU hangchecks or poll limits, and
  #      statically verified `MURO_ARENA_WORDS` and `MURO_MAX_CALL_DEPTH` bounds.

  import Bitwise

  alias Muro.Emit.Wgsl.Structured

  @wg 64
  @max_groups 65_535
  @u32_max 4_294_967_295
  @max_slot_enc 8_191
  @max_jmp_target 67_108_863
  @max_leaf_subtree_lines 2_000
  @max_leaf_total_lines 6_600
  @max_leaves 24
  @max_inline_ast_nodes 20
  @max_inline_depth 4
  @trust "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

  # Top-level VM opcodes (6 bits: 0..63).
  @op_halt 0
  @op_mov 1
  @op_mov2 2
  @op_mov4 3
  @op_copy 4
  @op_zero 5
  @op_const_s 6
  @op_const32 7
  @op_const64 8
  @op_unop 9
  @op_binop32 10
  @op_binop64 11
  @op_jmp 12
  @op_jz 13
  @op_jnz 14
  @op_switch 15
  @op_call 16
  @op_call_ret 17
  @op_ret 18
  @op_ret_void 19
  @op_leaf 20
  @op_leaf_ret 21
  @op_addr 22
  @op_add_imm 23
  @op_load_ptr 24
  @op_load_ptr1 25
  @op_load_ptr4 26
  @op_ret_ptr 27
  @op_idx_ptr 28
  @op_leaf_roff 29
  @op_call_roff 30
  @op_store_roff 31

  # Unary subops (OP_UNOP).
  @un_u8_mask 0
  @un_u8_not 1
  @un_u32_not 2
  @un_u32_suc 3
  @un_u32_pred 4
  @un_u32_to_u64 5
  @un_u8_to_u64 6
  @un_u64_not 7
  @un_f32_neg 8
  @un_f32_rsqrt 9

  # 32-bit / 8-bit / F32 / Nat binary subops (OP_BINOP32).
  @b32_u32_add 0
  @b32_u32_sub 1
  @b32_u32_mul 2
  @b32_u32_and 3
  @b32_u32_or 4
  @b32_u32_xor 5
  @b32_u32_shl 6
  @b32_u32_shr 7
  @b32_u32_eq 8
  @b32_u32_lt 9
  @b32_u32_le 10
  @b32_u32_div 11
  @b32_u32_rem 12
  @b32_u8_add 13
  @b32_u8_sub 14
  @b32_u8_mul 15
  @b32_u8_and 16
  @b32_u8_or 17
  @b32_u8_xor 18
  @b32_u8_shl 19
  @b32_u8_shr 20
  @b32_u8_eq 21
  @b32_u8_lt 22
  @b32_u8_le 23
  @b32_u8_div 24
  @b32_u8_rem 25
  @b32_nat_minus 26
  @b32_f32_add 27
  @b32_f32_sub 28
  @b32_f32_mul 29
  @b32_f32_div 30
  @b32_f32_min 31
  @b32_f32_max 32
  @b32_f32_flt 33
  @b32_f32_fle 34

  # 64-bit binary subops (OP_BINOP64).
  @b64_add 0
  @b64_sub 1
  @b64_mul 2
  @b64_and 3
  @b64_or 4
  @b64_xor 5
  @b64_shl 6
  @b64_shr 7
  @b64_ishr 8
  @b64_eq 9
  @b64_lt 10
  @b64_le 11
  @b64_ilt 12
  @b64_ile 13
  @b64_div 14
  @b64_rem 15
  @b64_idiv 16
  @b64_irem 17

  @doc false
  def emit_shader(
        name,
        spec,
        host,
        ctx,
        direct_st,
        main_exec_lines,
        fields,
        unique_inputs,
        buf_map
      ) do
    ptr_index_fns = detect_ptr_index_fns(direct_st)
    mut_bc_fns = detect_mut_bc_fns(direct_st, ctx)
    leaves = select_native_leaves(main_exec_lines, direct_st, ptr_index_fns)
    leaf_by_name = Map.new(leaves, fn l -> {l.name, l} end)

    {root_env, root_init_wgsl, root_param_words, root_body_ast, ret_ty} =
      prepare_root(spec, host, fields, buf_map)

    out_words = Structured.type_words(ret_ty)

    vm0 = %{
      ctx: ctx,
      direct_st: direct_st,
      ptr_index_fns: ptr_index_fns,
      mut_bc_fns: mut_bc_fns,
      leaves: leaves,
      leaf_by_name: leaf_by_name,
      fns: %{},
      fn_order: [],
      compiling: MapSet.new(),
      inline_depth: 0,
      label_id: 0,
      used_u64: false,
      used_u64_ops: MapSet.new(),
      used_opt_u32: false,
      used_opt_u64: false,
      used_f32: false,
      used_u8_ops: false
    }

    with {:ok, root_meta, vm1} <-
           compile_root_fn(root_body_ast, root_env, root_param_words, ret_ty, vm0),
         {:ok, words, max_depth, vm_state_words, arena_words} <-
           assemble_program(root_meta, out_words, vm1),
         :ok <- check_u32_bound(arena_words, name) do
      wgsl =
        render_wgsl(
          name,
          ret_ty,
          out_words,
          root_init_wgsl,
          fields,
          unique_inputs,
          buf_map,
          words,
          max_depth,
          vm_state_words,
          arena_words,
          vm1
        )

      {:ok, wgsl, arena_words, words}
    end
  end

  # ---------------------------------------------------------------------
  # Slot sizing helpers (1-word u32 pointer for `arena_ty?` values)
  # ---------------------------------------------------------------------

  defp slot_words(ty) do
    if Structured.arena_ty?(ty), do: 1, else: Structured.type_words(ty)
  end

  defp param_slot_offsets(params) do
    {offs, _} =
      Enum.map_reduce(params, 0, fn {_pn, pty}, off ->
        {off, off + slot_words(pty)}
      end)

    offs
  end

  defp raw_field_offsets(fields) do
    {offs, _} =
      Enum.map_reduce(fields, 0, fn {_fn, fty}, off ->
        {off, off + Structured.type_words(fty)}
      end)

    offs
  end

  # ---------------------------------------------------------------------
  # Detection of pure affine indexed arena projections / loads
  # ---------------------------------------------------------------------

  defp detect_mut_bc_fns(direct_st, ctx) do
    by_muro_name = Enum.group_by(Map.values(direct_st.fns), & &1.name)

    for {muro_name, [meta]} <- by_muro_name,
        is_integer(meta.mut_param),
        Structured.arena_ty?(meta.ret_ty),
        not self_rec_run?(muro_name, ctx),
        into: %{} do
      {muro_name, %{mut_param: meta.mut_param, live_mask: meta.live_mask, params: meta.params}}
    end
  end

  defp self_rec_run?(name, ctx) do
    case fn_sig(name, ctx) do
      {:ok, sig} ->
        not MapSet.member?(sig.all_param_names, name) and mentions_var?(name, sig.body)

      _ ->
        true
    end
  end

  # Recognizes unique 2-parameter helpers already lowered by `Structured` into
  # clamped affine arena indexing: `(p0 + (min(p1, MAXu) * STRIDEu))`, either
  # returning a sub-pointer (`arena_ty?(ret_ty)`) or loading an inline value.
  defp detect_ptr_index_fns(direct_st) do
    by_muro_name = Enum.group_by(Map.values(direct_st.fns), & &1.name)

    for {muro_name, [meta]} <- by_muro_name,
        meta.mut_param == nil,
        meta.arena_peak == 0,
        length(meta.params) == 2,
        [{_, p0_ty}, {_, p1_ty}] = meta.params,
        Structured.arena_ty?(p0_ty),
        p1_ty in [:nat, :u32] or match?({:nat, _}, p1_ty),
        info = parse_affine_index_src(meta),
        info != nil,
        into: %{} do
      {muro_name, info}
    end
  end

  defp parse_affine_index_src(meta) do
    lines = meta.src |> String.trim() |> String.split("\n")

    if length(lines) != 3 do
      nil
    else
      [sig_line, body_line, _close] = lines

      case Regex.run(
             ~r/\Afn\s+\S+\((p0_[A-Za-z0-9_]+):\s*u32,\s*(p1_[A-Za-z0-9_]+):\s*u32\)/,
             sig_line
           ) do
        [_, p0, p1] ->
          idx_pat =
            "\\(#{Regex.escape(p0)} \\+ \\(min\\(#{Regex.escape(p1)}, (\\d+)u\\) \\* (\\d+)u\\)\\)"

          cond do
            Structured.arena_ty?(meta.ret_ty) ->
              case Regex.run(~r/\A\s*return #{idx_pat};\z/, body_line) do
                [_, max_s, stride_s] ->
                  max_i = String.to_integer(max_s)
                  stride = String.to_integer(stride_s)

                  if max_i <= 65_535,
                    do: {:ptr, max_i, stride, meta.ret_ty},
                    else: nil

                _ ->
                  nil
              end

            true ->
              case Regex.run(
                     ~r/\A\s*return (?:muro_a_load_[A-Za-z0-9_]+\(#{idx_pat}\)|muro_arena\[#{idx_pat}\]);\z/,
                     body_line
                   ) do
                [_, max_s, stride_s] ->
                  max_i = String.to_integer(max_s)
                  stride = String.to_integer(stride_s)

                  if max_i <= 65_535 and meta.ret_ty not in [:u8, :wbool],
                    do: {:load, max_i, stride, meta.ret_ty},
                    else: nil

                [_, "", "", max_s, stride_s] ->
                  max_i = String.to_integer(max_s)
                  stride = String.to_integer(stride_s)

                  if max_i <= 65_535 and meta.ret_ty not in [:u8, :wbool],
                    do: {:load, max_i, stride, meta.ret_ty},
                    else: nil

                _ ->
                  nil
              end
          end

        _ ->
          nil
      end
    end
  end

  # ---------------------------------------------------------------------
  # Native leaf selection (general call-graph heuristic, zero hardcoded names)
  # ---------------------------------------------------------------------

  defp select_native_leaves(main_exec_lines, direct_st, ptr_index_fns) do
    metas = Map.values(direct_st.fns)
    by_wgsl = Map.new(metas, &{&1.wgsl_name, &1})
    by_muro_name = Enum.group_by(metas, & &1.name)

    ordered_wgsl =
      Enum.map(direct_st.fn_order, fn k -> Map.fetch!(direct_st.fns, k).wgsl_name end)

    info_by_wgsl =
      Map.new(metas, fn m ->
        body_rest =
          case String.split(m.src, "\n", parts: 2) do
            [_, rest] -> rest
            _ -> ""
          end

        cs =
          Regex.scan(~r/\b(muro_f_[A-Za-z0-9_]+)\s*\(/, body_rest)
          |> Enum.map(fn [_, c] -> c end)
          |> Enum.filter(&Map.has_key?(by_wgsl, &1))

        uses_sp =
          m.arena_peak > 0 or
            String.contains?(m.src, "muro_sp") or
            String.contains?(m.src, "muro_a_alloc") or
            String.contains?(m.src, "muro_a_zero")

        arena_rw =
          String.contains?(body_rest, "muro_a_load_") or
            String.contains?(body_rest, "muro_a_store_") or
            String.contains?(body_rest, "muro_a_copy(")

        has_loop =
          String.contains?(body_rest, "loop {") or
            String.contains?(body_rest, "for (")

        own = length(String.split(m.src, "\n"))

        {m.wgsl_name,
         %{
           meta: m,
           own: own,
           callees: cs,
           uses_sp: uses_sp,
           arena_rw: arena_rw,
           has_loop: has_loop
         }}
      end)

    main_text = Enum.join(main_exec_lines, "\n")

    main_calls =
      Regex.scan(~r/\b(muro_f_[A-Za-z0-9_]+)\s*\(/, main_text)
      |> Enum.map(fn [_, c] -> c end)
      |> Enum.filter(&Map.has_key?(by_wgsl, &1))

    {sp_free, has_loop_trans, subtree_lines} =
      Enum.reduce(ordered_wgsl, {%{}, %{}, %{}}, fn w, {sf, hl, st} ->
        inf = Map.fetch!(info_by_wgsl, w)
        cs = inf.callees

        w_sf = not inf.uses_sp and Enum.all?(cs, &Map.get(sf, &1, false))
        w_hl = inf.has_loop or Enum.any?(cs, &Map.get(hl, &1, false))
        w_st = inf.own + Enum.reduce(cs, 0, fn c, s -> s + Map.get(st, c, 0) end)

        {Map.put(sf, w, w_sf), Map.put(hl, w, w_hl), Map.put(st, w, w_st)}
      end)

    unique_candidates =
      for {muro_name, [meta]} <- by_muro_name,
          not Map.has_key?(ptr_index_fns, muro_name),
          length(meta.params) > 0,
          w = meta.wgsl_name,
          Map.get(sp_free, w, false),
          sub = Map.get(subtree_lines, w, 0),
          sub > 0 and sub <= @max_leaf_subtree_lines,
          Map.get(has_loop_trans, w, false) or meta.mut_param != nil or sub >= 12,
          into: %{} do
        {w, %{name: muro_name, meta: meta, wgsl_name: w, sub: sub}}
      end

    picked_set =
      greedy_pick_leaves(
        MapSet.new(),
        unique_candidates,
        ordered_wgsl,
        info_by_wgsl,
        main_calls,
        subtree_lines,
        0
      )

    final_rr = compute_residual_reach(picked_set, main_calls, ordered_wgsl, info_by_wgsl)

    picked_set
    |> Enum.filter(&(Map.get(final_rr, &1, 0) > 0))
    |> Enum.map(&Map.fetch!(unique_candidates, &1))
    |> Enum.sort_by(& &1.name)
    |> Enum.with_index()
    |> Enum.map(fn {cand, idx} ->
      %{
        id: idx,
        name: cand.name,
        wgsl_name: cand.wgsl_name,
        meta: cand.meta,
        param_slot_offsets: param_slot_offsets(cand.meta.params),
        ret_words: Structured.type_words(cand.meta.ret_ty)
      }
    end)
  end

  defp greedy_pick_leaves(picked, _cands, _ordered, _info, _main_calls, _sub, step)
       when step >= 96 do
    picked
  end

  defp greedy_pick_leaves(
         picked,
         cands,
         ordered_wgsl,
         info_by_wgsl,
         main_calls,
         subtree_lines,
         step
       ) do
    rr0 = compute_residual_reach(picked, main_calls, ordered_wgsl, info_by_wgsl)
    picked = MapSet.filter(picked, &(Map.get(rr0, &1, 0) > 0))

    if MapSet.size(picked) >= @max_leaves do
      picked
    else
      rr = compute_residual_reach(picked, main_calls, ordered_wgsl, info_by_wgsl)
      rw = compute_residual_work(picked, ordered_wgsl, info_by_wgsl)
      tot = Enum.reduce(picked, 0, fn p, acc -> acc + Map.fetch!(subtree_lines, p) end)

      best =
        cands
        |> Enum.reduce(nil, fn {w, cand}, acc ->
          r = Map.get(rr, w, 0)

          if MapSet.member?(picked, w) or r < 1 do
            acc
          else
            cand_picked = MapSet.put(picked, w)
            rr_after = compute_residual_reach(cand_picked, main_calls, ordered_wgsl, info_by_wgsl)

            freed =
              Enum.reduce(picked, 0, fn p, f ->
                if Map.get(rr_after, p, 0) == 0, do: f + Map.fetch!(subtree_lines, p), else: f
              end)

            net_cost = cand.sub - freed

            if tot + net_cost > @max_leaf_total_lines do
              acc
            else
              work_w = Map.get(rw, w, cand.sub)

              # Favor compact high-reach leaves and enclosing loops/mutators that supersede sub-leaves.
              denom = max(net_cost, 64)
              density = div(r * work_w * 1_000, denom)
              key = {density, -net_cost, cand.name}

              case acc do
                nil -> {key, w}
                {best_key, _} when key > best_key -> {key, w}
                _ -> acc
              end
            end
          end
        end)

      case best do
        nil ->
          picked

        {_key, chosen_w} ->
          greedy_pick_leaves(
            MapSet.put(picked, chosen_w),
            cands,
            ordered_wgsl,
            info_by_wgsl,
            main_calls,
            subtree_lines,
            step + 1
          )
      end
    end
  end

  defp compute_residual_reach(picked, main_calls, ordered_wgsl, info_by_wgsl) do
    reach0 =
      Enum.reduce(main_calls, %{}, fn c, acc ->
        Map.update(acc, c, 1, &(&1 + 1))
      end)

    ordered_wgsl
    |> Enum.reverse()
    |> Enum.reduce(reach0, fn w, acc ->
      r = Map.get(acc, w, 0)

      if r == 0 or MapSet.member?(picked, w) do
        acc
      else
        inf = Map.fetch!(info_by_wgsl, w)
        mult = if inf.has_loop, do: 8, else: 1

        Enum.reduce(inf.callees, acc, fn c, a2 ->
          Map.update(a2, c, r * mult, &(&1 + r * mult))
        end)
      end
    end)
  end

  defp compute_residual_work(picked, ordered_wgsl, info_by_wgsl) do
    Enum.reduce(ordered_wgsl, %{}, fn w, acc ->
      inf = Map.fetch!(info_by_wgsl, w)
      mut_bonus = if inf.meta.mut_param != nil, do: 180, else: 0
      base = inf.own + if(inf.arena_rw, do: 30, else: 0) + mut_bonus

      inner =
        Enum.reduce(inf.callees, 0, fn c, s ->
          if MapSet.member?(picked, c), do: s + 160, else: s + Map.get(acc, c, 0)
        end)

      mult = if inf.has_loop, do: 12, else: 1
      Map.put(acc, w, (base + inner) * mult)
    end)
  end

  defp transitive_callees(root, callees_map) do
    do_trans([root], callees_map, MapSet.new([root]))
  end

  defp do_trans([], _callees_map, vis), do: vis

  defp do_trans([u | rest], callees_map, vis) do
    nexts =
      callees_map
      |> Map.get(u, [])
      |> Enum.reject(&MapSet.member?(vis, &1))

    vis2 = Enum.reduce(nexts, vis, &MapSet.put(&2, &1))
    do_trans(nexts ++ rest, callees_map, vis2)
  end

  # ---------------------------------------------------------------------
  # Root kernel parameter layout (copied into root frame in `main()`)
  # ---------------------------------------------------------------------

  defp prepare_root(spec, host, fields, buf_map) do
    out_words = Structured.type_words(spec.elem)
    field_by_scalar = build_scalar_field_map(fields)

    {env_scalars, scalar_inits, slot_after_scalars} =
      init_root_scalars(host, field_by_scalar, out_words)

    case spec.fun do
      {:map, pname, ta, body} ->
        [{x, _}] = spec.inputs
        bx = Map.fetch!(buf_map, x)

        {in_lines, env, next_slot} =
          init_root_input(pname, ta, bx, out_words, slot_after_scalars, env_scalars)

        {env, scalar_inits ++ in_lines, next_slot, body, spec.elem}

      {:zip, px, ta, py, tb, body} ->
        [{x, _}, {y, _}] = spec.inputs
        bx = Map.fetch!(buf_map, x)
        by = Map.fetch!(buf_map, y)

        {l1, env1, slot1} =
          init_root_input(px, ta, bx, out_words, slot_after_scalars, env_scalars)

        {l2, env2, slot2} =
          init_root_input(py, tb, by, out_words, slot1, env1)

        {env2, scalar_inits ++ l1 ++ l2, slot2, body, spec.elem}

      {:gen, pname, body} ->
        slot = slot_after_scalars
        init_line = "muro_arena[muro_fp0 + #{slot}u] = muro_ix;"

        env =
          if pname == "_",
            do: env_scalars,
            else: put_env(env_scalars, pname, {:index_slot, slot, :u32}, :fresh)

        {env, scalar_inits ++ [init_line], slot + 1, body, spec.elem}
    end
  end

  defp build_scalar_field_map(fields) do
    Enum.reduce(fields, %{}, fn
      {fname, {:scalar, name}}, acc -> Map.put(acc, {:scalar, name}, fname)
      {fname, {:scalar_lo, name}}, acc -> Map.put(acc, {:scalar_lo, name}, fname)
      {fname, {:scalar_hi, name}}, acc -> Map.put(acc, {:scalar_hi, name}, fname)
      _, acc -> acc
    end)
  end

  defp init_root_scalars(host, field_by_scalar, _out_words) do
    {env, lines, slot} =
      Enum.reduce(host.scalar_entries, {%{}, [], 0}, fn %{id: id, name: name, kind: kind},
                                                        {eacc, lacc, sl} ->
        active? = Map.get(host.final_scope, name) == id

        if not active? do
          {eacc, lacc, sl}
        else
          if kind in [:u64, :i64] do
            flo = Map.fetch!(field_by_scalar, {:scalar_lo, name})
            fhi = Map.fetch!(field_by_scalar, {:scalar_hi, name})

            ls = [
              "muro_arena[muro_fp0 + #{sl}u] = params.#{flo};",
              "muro_arena[muro_fp0 + #{sl + 1}u] = params.#{fhi};"
            ]

            {put_env(eacc, name, {:slot, sl, kind}, :fresh), lacc ++ ls, sl + 2}
          else
            f = Map.fetch!(field_by_scalar, {:scalar, name})

            rhs =
              case kind do
                :u8 -> "(params.#{f} & 255u)"
                _ -> "params.#{f}"
              end

            ls = ["muro_arena[muro_fp0 + #{sl}u] = #{rhs};"]
            {put_env(eacc, name, {:slot, sl, kind}, :fresh), lacc ++ ls, sl + 1}
          end
        end
      end)

    disp_name =
      case host.dispatch do
        {:nat, disp_id} ->
          case Map.get(host.nats_by_id, disp_id) do
            %{name: dname} -> if Map.get(host.final_scope, dname) == disp_id, do: dname, else: nil
            nil -> nil
          end

        {:input, disp_vec_id} ->
          case Map.get(host.inputs_by_id, disp_vec_id) do
            %{len_ref: {:param, len_id}} ->
              case Map.get(host.nats_by_id, len_id) do
                %{name: lname} ->
                  if Map.get(host.final_scope, lname) == len_id, do: lname, else: nil

                nil ->
                  nil
              end

            _ ->
              nil
          end
      end

    if disp_name do
      ls = ["muro_arena[muro_fp0 + #{slot}u] = params.n;"]
      {put_env(env, disp_name, {:slot, slot, :nat}, :fresh), lines ++ ls, slot + 1}
    else
      {env, lines, slot}
    end
  end

  defp init_root_input("_", _ty, _buf_name, _out_words, slot, env) do
    {[], env, slot}
  end

  defp init_root_input(pname, ty, buf_name, _out_words, slot, env) do
    w = Structured.type_words(ty)

    if Structured.arena_ty?(ty) do
      ptr_slot = slot
      buf_slot = slot + 1

      norm =
        collect_field_normalizers(ty, 0)
        |> Enum.map(fn
          {:u8, off} ->
            "muro_arena[muro_fp0 + #{buf_slot + off}u] = muro_arena[muro_fp0 + #{buf_slot + off}u] & 255u;"

          {:wbool, off} ->
            "muro_arena[muro_fp0 + #{buf_slot + off}u] = select(0u, 1u, muro_arena[muro_fp0 + #{buf_slot + off}u] != 0u);"
        end)

      copy_lines =
        [
          "for (var muro_k: u32 = 0u; muro_k < #{w}u; muro_k = muro_k + 1u) {",
          "    muro_arena[muro_fp0 + #{buf_slot}u + muro_k] = #{buf_name}[muro_ix * #{w}u + muro_k];",
          "}"
        ] ++
          norm ++
          ["muro_arena[muro_fp0 + #{ptr_slot}u] = muro_fp0 + #{buf_slot}u;"]

      {copy_lines, put_env(env, pname, {:slot, ptr_slot, ty}, {:root, ptr_slot, {0, w}}),
       buf_slot + w}
    else
      copy_lines =
        cond do
          ty == :u8 ->
            ["muro_arena[muro_fp0 + #{slot}u] = (#{buf_name}[muro_ix] & 255u);"]

          ty == :wbool ->
            ["muro_arena[muro_fp0 + #{slot}u] = select(0u, 1u, #{buf_name}[muro_ix] != 0u);"]

          w == 1 ->
            ["muro_arena[muro_fp0 + #{slot}u] = #{buf_name}[muro_ix];"]

          true ->
            norm =
              collect_field_normalizers(ty, 0)
              |> Enum.map(fn
                {:u8, off} ->
                  "muro_arena[muro_fp0 + #{slot + off}u] = muro_arena[muro_fp0 + #{slot + off}u] & 255u;"

                {:wbool, off} ->
                  "muro_arena[muro_fp0 + #{slot + off}u] = select(0u, 1u, muro_arena[muro_fp0 + #{slot + off}u] != 0u);"
              end)

            [
              "for (var muro_k: u32 = 0u; muro_k < #{w}u; muro_k = muro_k + 1u) {",
              "    muro_arena[muro_fp0 + #{slot}u + muro_k] = #{buf_name}[muro_ix * #{w}u + muro_k];",
              "}"
            ] ++ norm
        end

      {copy_lines, put_env(env, pname, {:slot, slot, ty}, :fresh), slot + w}
    end
  end

  defp collect_field_normalizers(:u8, off), do: [{:u8, off}]
  defp collect_field_normalizers(:wbool, off), do: [{:wbool, off}]
  defp collect_field_normalizers({:opt, :u8}, off), do: [{:wbool, off}, {:u8, off + 1}]
  defp collect_field_normalizers({:opt, _}, off), do: [{:wbool, off}]

  defp collect_field_normalizers({:pair, a, b}, off) do
    collect_field_normalizers(a, off) ++
      collect_field_normalizers(b, off + Structured.type_words(a))
  end

  defp collect_field_normalizers({:struct, _, _, fields}, off) do
    {acc, _} =
      Enum.reduce(fields, {[], off}, fn {_fn, fty}, {l, o} ->
        {l ++ collect_field_normalizers(fty, o), o + Structured.type_words(fty)}
      end)

    acc
  end

  defp collect_field_normalizers(_, _off), do: []

  # ---------------------------------------------------------------------
  # Bytecode compiler (destination-passing style + by-ref `arena_ty?` ptrs)
  # ---------------------------------------------------------------------

  defp new_fn_state(cur_slot, mut_slot \\ nil) do
    %{
      cur: cur_slot,
      max: cur_slot,
      mut_slot: mut_slot,
      insns: [],
      callees: MapSet.new()
    }
  end

  defp alloc_slot(fs, words) do
    s = fs.cur
    c2 = s + words
    {s, %{fs | cur: c2, max: max(fs.max, c2)}}
  end

  defp restore_slot(fs, saved), do: %{fs | cur: saved}

  defp emit_i(fs, insn), do: %{fs | insns: [insn | fs.insns]}

  defp fresh_label(vm) do
    id = vm.label_id
    {{:lbl, id}, %{vm | label_id: id + 1}}
  end

  defp compile_root_fn(body_ast, env, param_words, ret_ty, vm) do
    fs0 = new_fn_state(param_words)

    with {:ok, _ty, fs1, vm1} <- compile_to(body_ast, env, ret_ty, :ret, nil, fs0, vm) do
      meta = %{
        name: "__root__",
        param_words: param_words,
        frame_words: fs1.max,
        ret_words: Structured.type_words(ret_ty),
        insns: Enum.reverse(fs1.insns),
        callees: fs1.callees
      }

      {:ok, meta, vm1}
    end
  end

  defp ensure_bc_fn(name, sig, vm) do
    case Map.fetch(vm.fns, name) do
      {:ok, meta} ->
        {:ok, meta, vm}

      :error ->
        if MapSet.member?(vm.compiling, name) do
          {:error, "recursion is outside the U32 fragment"}
        else
          compile_bc_fn(name, sig, vm)
        end
    end
  end

  defp compile_bc_fn(name, sig, vm) do
    %{body: body, params: live_params, active_params: active_params, ret_ty: ret_ty} = sig
    param_offsets = param_slot_offsets(live_params)
    param_words = Enum.reduce(live_params, 0, fn {_, ty}, acc -> acc + slot_words(ty) end)
    active_indices = MapSet.new(Map.values(active_params))

    env0 =
      Enum.reduce(active_params, %{}, fn {pname, idx}, acc ->
        {_pn, pty} = Enum.at(live_params, idx)
        off = Enum.at(param_offsets, idx)

        prov =
          if Structured.arena_ty?(pty),
            do: {:root, off, {0, Structured.type_words(pty)}},
            else: :fresh

        put_env(acc, pname, {:slot, off, pty}, prov)
      end)

    is_self_rec = not MapSet.member?(sig.all_param_names, name) and mentions_var?(name, body)

    mut_slot =
      if is_self_rec do
        nil
      else
        case Map.get(vm.mut_bc_fns, name) do
          %{mut_param: midx} -> Enum.at(param_offsets, midx)
          nil -> nil
        end
      end

    {entry_lbl, vm} = fresh_label(vm)
    fs0 = new_fn_state(param_words, mut_slot)

    {tail, fs0} =
      if is_self_rec do
        varying_indices =
          find_varying_tail_params(body, name, live_params, sig.live_mask, active_indices)

        {tparams, fs_pro} =
          live_params
          |> Enum.zip(param_offsets)
          |> Enum.with_index()
          |> Enum.map_reduce(fs0, fn {{{pn, pty}, off}, idx}, f_acc ->
            active? = MapSet.member?(active_indices, idx)
            varying? = MapSet.member?(varying_indices, idx)

            if active? and varying? and Structured.arena_ty?(pty) do
              w = Structured.type_words(pty)
              {buf_slot, f1} = alloc_slot(f_acc, w)
              f1 = emit_load_ptr_insns(f1, buf_slot, off, 0, w)
              f1 = emit_i(f1, {:addr, off, buf_slot})
              {{pn, pty, off, w, buf_slot, true}, f1}
            else
              {{pn, pty, off, Structured.type_words(pty), nil, active?}, f_acc}
            end
          end)

        t = %{
          name: name,
          entry_lbl: entry_lbl,
          live_mask: sig.live_mask,
          params: tparams
        }

        {t, emit_i(fs_pro, {:label, entry_lbl})}
      else
        {nil, fs0}
      end

    vm_in = %{vm | compiling: MapSet.put(vm.compiling, name), inline_depth: 0}

    with {:ok, _rty, fs1, vm1} <- compile_to(body, env0, ret_ty, :ret, tail, fs0, vm_in) do
      meta = %{
        name: name,
        param_words: param_words,
        param_offsets: param_offsets,
        frame_words: fs1.max,
        ret_words: Structured.type_words(ret_ty),
        ret_ty: ret_ty,
        live_mask: sig.live_mask,
        params: live_params,
        insns: Enum.reverse(fs1.insns),
        callees: fs1.callees
      }

      vm2 = %{
        vm1
        | compiling: MapSet.delete(vm1.compiling, name),
          inline_depth: vm.inline_depth,
          fns: Map.put(vm1.fns, name, meta),
          fn_order: vm1.fn_order ++ [name]
      }

      {:ok, meta, vm2}
    end
  end

  defp find_varying_tail_params(body, fn_name, live_params, live_mask, active_indices) do
    scan_varying(
      body,
      fn_name,
      live_params,
      live_mask,
      active_indices,
      MapSet.new(),
      MapSet.new()
    )
  end

  defp scan_varying({:ann, e, _}, fn_name, lp, lm, act, sh, acc),
    do: scan_varying(e, fn_name, lp, lm, act, sh, acc)

  defp scan_varying({:lam, _, _, b, body}, fn_name, lp, lm, act, sh, acc) do
    sh2 = if b == "_", do: sh, else: MapSet.put(sh, b)
    scan_varying(body, fn_name, lp, lm, act, sh2, acc)
  end

  defp scan_varying({:letp, s, a, b, body}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)
    sh2 = sh |> put_non_wild(a) |> put_non_wild(b)
    scan_varying(body, fn_name, lp, lm, act, sh2, acc)
  end

  defp scan_varying({:mnat, s, _, _, z, pn, sb}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)
    acc = scan_varying(z, fn_name, lp, lm, act, sh, acc)
    scan_varying(sb, fn_name, lp, lm, act, put_non_wild(sh, pn), acc)
  end

  defp scan_varying({:munit, s, _, _, u}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)
    scan_varying(u, fn_name, lp, lm, act, sh, acc)
  end

  defp scan_varying({:mwbool, s, _, _, branches}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)

    Enum.reduce(branches, acc, fn {_, _, b}, a ->
      scan_varying(b, fn_name, lp, lm, act, sh, a)
    end)
  end

  defp scan_varying({:mopt, s, _, _, branches}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)

    Enum.reduce(branches, acc, fn {_, bs, b}, a ->
      sh2 = Enum.reduce(bs, sh, &put_non_wild(&2, &1))
      scan_varying(b, fn_name, lp, lm, act, sh2, a)
    end)
  end

  defp scan_varying({:mdata, s, _, _, branches}, fn_name, lp, lm, act, sh, acc) do
    acc = scan_varying(s, fn_name, lp, lm, act, sh, acc)

    Enum.reduce(branches, acc, fn {_, bs, b}, a ->
      sh2 = Enum.reduce(bs, sh, &put_non_wild(&2, &1))
      scan_varying(b, fn_name, lp, lm, act, sh2, a)
    end)
  end

  defp scan_varying({:app, _, _} = app, fn_name, lp, lm, act, sh, acc) do
    case collect_apps(app, []) do
      {{:lam, _, _, _, _} = lam, args} ->
        case peel_lams(lam, args, []) do
          {:ok, binds, body} ->
            acc =
              Enum.reduce(binds, acc, fn {_, _, _, arg}, a ->
                scan_varying(arg, fn_name, lp, lm, act, sh, a)
              end)

            sh2 = Enum.reduce(binds, sh, fn {_, _, bn, _}, s -> put_non_wild(s, bn) end)
            scan_varying(body, fn_name, lp, lm, act, sh2, acc)

          _ ->
            acc
        end

      {{head_tag, ^fn_name}, args} when head_tag in [:var, :def] ->
        if MapSet.member?(sh, fn_name) do
          Enum.reduce(args, acc, &scan_varying(&1, fn_name, lp, lm, act, sh, &2))
        else
          live_args = filter_live(args, lm)

          acc =
            live_args
            |> Enum.zip(lp)
            |> Enum.with_index()
            |> Enum.reduce(acc, fn {{arg, {pn, _pty}}, idx}, a ->
              if MapSet.member?(act, idx) do
                same? =
                  not MapSet.member?(sh, pn) and
                    match?({:var, ^pn}, unwrap_ann(arg))

                if same?, do: a, else: MapSet.put(a, idx)
              else
                a
              end
            end)

          Enum.reduce(args, acc, &scan_varying(&1, fn_name, lp, lm, act, sh, &2))
        end

      {head, args} ->
        acc = scan_varying(head, fn_name, lp, lm, act, sh, acc)
        Enum.reduce(args, acc, &scan_varying(&1, fn_name, lp, lm, act, sh, &2))
    end
  end

  defp scan_varying(t, fn_name, lp, lm, act, sh, acc) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce(acc, &scan_varying(&1, fn_name, lp, lm, act, sh, &2))
  end

  defp scan_varying(l, fn_name, lp, lm, act, sh, acc) when is_list(l) do
    Enum.reduce(l, acc, &scan_varying(&1, fn_name, lp, lm, act, sh, &2))
  end

  defp scan_varying(_, _fn_name, _lp, _lm, _act, _sh, acc), do: acc

  defp put_non_wild(set, "_"), do: set
  defp put_non_wild(set, name), do: MapSet.put(set, name)

  # Compile expression into a readable value slot (1-word ptr if `arena_ty?`,
  # inline words otherwise), avoiding copies when already in a frame slot.
  defp compile_to_slot(term, env, exp, fs, vm) do
    case unwrap_ann(term) do
      {:var, name} when is_map_key(env, name) ->
        case Map.fetch!(env, name) do
          {:slot, s, ty} ->
            {:ok, s, ty, fs, vm}

          {:index_slot, s, ty} ->
            {:ok, s, ty, fs, vm}

          {:ptr_field_ref, ptr_slot, 0, ty} ->
            {:ok, ptr_slot, ty, fs, vm}

          {:ptr_field_ref, ptr_slot, off, ty} ->
            {t, fs} = alloc_slot(fs, 1)
            fs = emit_i(fs, {:add_imm, t, ptr_slot, off})
            {:ok, t, ty, fs, vm}

          {:ptr_field_val, ptr_slot, off, ty} ->
            w = Structured.type_words(ty)
            {t, fs} = alloc_slot(fs, w)
            fs = emit_load_ptr_insns(fs, t, ptr_slot, off, w)
            {:ok, t, ty, fs, vm}
        end

      _ ->
        with {:ok, ty} <- infer_ty(term, env, exp, vm) do
          sw = slot_words(ty)
          {s, fs1} = alloc_slot(fs, sw)

          with {:ok, rty, fs2, vm2} <- compile_to(term, env, ty, {:slot, s}, nil, fs1, vm) do
            {:ok, s, rty, fs2, vm2}
          end
        end
    end
  end

  # Golden lifetime rule: when a compound form (`letp`, `mdata`, `mwbool`, `mopt`,
  # `mnat`, `munit`, applied lambda) targets `{:slot, d}` with an `arena_ty?` result,
  # allocate a single caller-owned raw buffer `buf` up front, compile the compound form
  # into `{:raw, buf}` so all internal temporaries are reclaimed cleanly on exit, and
  # store `fp + buf` into `d`.
  defp maybe_box_arena_compound(term, env, exp, {:slot, d}, _tail, fs, vm, compile_fun) do
    with {:ok, rty} <- infer_ty(term, env, exp, vm) do
      if Structured.arena_ty?(rty) do
        {buf, fs} = alloc_slot(fs, Structured.type_words(rty))

        with {:ok, rty2, fs, vm} <- compile_fun.({:raw, buf}, nil, fs, vm) do
          fs = emit_i(fs, {:addr, d, buf})
          {:ok, rty2, fs, vm}
        end
      else
        compile_fun.({:slot, d}, nil, fs, vm)
      end
    end
  end

  defp maybe_box_arena_compound(_term, _env, _exp, dst, tail, fs, vm, compile_fun) do
    compile_fun.(dst, tail, fs, vm)
  end

  # Write a non-arena source slot to dst ({:slot, d}, {:raw, d}, or :ret).
  defp emit_move_to_dst(src, words, {tag, dst}, fs) when tag in [:slot, :raw] do
    if dst == src do
      fs
    else
      emit_copy_insns(dst, src, words, fs)
    end
  end

  defp emit_move_to_dst(src, words, :ret, fs) do
    emit_i(fs, {:ret, src, words})
  end

  defp emit_move_to_dst(src, words, {:ret_off, off}, fs) do
    emit_i(fs, {:store_roff, off, src, words, 0})
  end

  defp emit_copy_insns(_dst, _src, 0, fs), do: fs
  defp emit_copy_insns(dst, src, 1, fs), do: emit_i(fs, {:mov, dst, src})
  defp emit_copy_insns(dst, src, 2, fs), do: emit_i(fs, {:mov2, dst, src})
  defp emit_copy_insns(dst, src, 4, fs), do: emit_i(fs, {:mov4, dst, src})
  defp emit_copy_insns(dst, src, words, fs), do: emit_i(fs, {:copy, dst, src, words})

  defp emit_load_ptr_insns(fs, _dst, _ptr, _off, 0), do: fs
  defp emit_load_ptr_insns(fs, dst, ptr, off, 1), do: emit_i(fs, {:load_ptr1, dst, ptr, off})
  defp emit_load_ptr_insns(fs, dst, ptr, off, 4), do: emit_i(fs, {:load_ptr4, dst, ptr, off})
  defp emit_load_ptr_insns(fs, dst, ptr, off, w), do: emit_i(fs, {:load_ptr, dst, ptr, off, w})

  defp emit_zero_to_dst(ty, dst, fs) do
    w = Structured.type_words(ty)

    case dst do
      {:raw, d} ->
        emit_i(fs, {:zero, d, w})

      {:slot, d} ->
        if Structured.arena_ty?(ty) do
          {buf, fs} = alloc_slot(fs, w)
          fs |> emit_i({:zero, buf, w}) |> emit_i({:addr, d, buf})
        else
          emit_i(fs, {:zero, d, w})
        end

      :ret ->
        saved = fs.cur
        {tmp, fs} = alloc_slot(fs, w)
        fs |> emit_i({:zero, tmp, w}) |> emit_i({:ret, tmp, w}) |> restore_slot(saved)

      {:ret_off, off} ->
        saved = fs.cur
        {tmp, fs} = alloc_slot(fs, w)

        fs
        |> emit_i({:zero, tmp, w})
        |> emit_i({:store_roff, off, tmp, w, 0})
        |> restore_slot(saved)
    end
  end

  defp emit_const_u32(val, {tag, dst}, fs) when tag in [:slot, :raw] do
    v = rem(val, 4_294_967_296)
    v = if v < 0, do: v + 4_294_967_296, else: v

    if v <= @max_slot_enc do
      emit_i(fs, {:const_s, dst, v})
    else
      emit_i(fs, {:const32, dst, v})
    end
  end

  defp emit_const_u32(val, :ret, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, 1)
    fs = emit_const_u32(val, {:slot, tmp}, fs)
    fs = emit_i(fs, {:ret, tmp, 1})
    restore_slot(fs, saved)
  end

  defp emit_const_u32(val, {:ret_off, off}, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, 1)
    fs = emit_const_u32(val, {:slot, tmp}, fs)
    fs = emit_i(fs, {:store_roff, off, tmp, 1, 0})
    restore_slot(fs, saved)
  end

  defp emit_const_u64(val, {tag, dst}, fs) when tag in [:slot, :raw] do
    u = band(val, 0xFFFF_FFFF_FFFF_FFFF)
    lo = band(u, 0xFFFF_FFFF)
    hi = band(bsr(u, 32), 0xFFFF_FFFF)
    emit_i(fs, {:const64, dst, lo, hi})
  end

  defp emit_const_u64(val, :ret, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, 2)
    fs = emit_const_u64(val, {:slot, tmp}, fs)
    fs = emit_i(fs, {:ret, tmp, 2})
    restore_slot(fs, saved)
  end

  defp emit_const_u64(val, {:ret_off, off}, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, 2)
    fs = emit_const_u64(val, {:slot, tmp}, fs)
    fs = emit_i(fs, {:store_roff, off, tmp, 2, 0})
    restore_slot(fs, saved)
  end

  # Main expression compiler into `dst` (`{:slot, d}`, `{:raw, d}`, or `:ret`).
  defp compile_to({:ann, e, _}, env, exp, dst, tail, fs, vm),
    do: compile_to(e, env, exp, dst, tail, fs, vm)

  defp compile_to({:var, name}, env, exp, dst, tail, fs, vm) do
    cond do
      Map.has_key?(env, name) ->
        compile_env_binding(Map.fetch!(env, name), dst, fs, vm)

      Map.has_key?(vm.ctx.ctors, name) ->
        %{data: dname, index: idx} = Map.fetch!(vm.ctx.ctors, name)

        with {:ok, dty} <- Structured.resolve_ty({:var, dname}, vm.ctx) do
          case dty do
            {:enum, _, _} -> {:ok, dty, emit_const_u32(idx, dst, fs), vm}
            {:struct, _, _, []} -> {:ok, dty, emit_const_u32(0, dst, fs), vm}
            _ -> {:error, "under-applied constructor #{name}"}
          end
        end

      Map.has_key?(vm.ctx.runs, name) ->
        compile_def_call(name, [], env, exp, dst, tail, fs, vm)

      true ->
        {:error, "unbound variable #{name} in WGSL VM"}
    end
  end

  defp compile_to({:def, name}, env, exp, dst, tail, fs, vm),
    do: compile_def_call(name, [], env, exp, dst, tail, fs, vm)

  defp compile_to(:ze, _env, _exp, dst, _tail, fs, vm),
    do: {:ok, :nat, emit_const_u32(0, dst, fs), vm}

  defp compile_to(:one, _env, _exp, dst, _tail, fs, vm),
    do: {:ok, :unit, emit_const_u32(0, dst, fs), vm}

  defp compile_to({:nat, n}, _env, _exp, dst, _tail, fs, vm) when is_integer(n) and n >= 0,
    do: {:ok, :nat, emit_const_u32(n, dst, fs), vm}

  defp compile_to({:su, inner}, env, _exp, dst, _tail, fs, vm) do
    case nat_closed(inner) do
      {:ok, n} ->
        {:ok, :nat, emit_const_u32(n + 1, dst, fs), vm}

      :error ->
        saved = fs.cur

        with {:ok, s, _nty, fs, vm} <- compile_to_slot(inner, env, :nat, fs, vm) do
          fs = emit_unop_to_dst(@un_u32_suc, s, 1, dst, fs)
          {:ok, :nat, restore_slot(fs, saved), vm}
        end
    end
  end

  defp compile_to({:word, true, []}, _env, _exp, dst, _tail, fs, vm),
    do: {:ok, :wbool, emit_const_u32(1, dst, fs), vm}

  defp compile_to({:word, false, []}, _env, _exp, dst, _tail, fs, vm),
    do: {:ok, :wbool, emit_const_u32(0, dst, fs), vm}

  defp compile_to({:word, {:lit, k, n}, []}, _env, _exp, dst, _tail, fs, vm)
       when k in [:u8, :u32, :u64, :i64] do
    case k do
      :u8 -> {:ok, :u8, emit_const_u32(band(n, 255), dst, fs), vm}
      :u32 -> {:ok, :u32, emit_const_u32(band(n, 0xFFFF_FFFF), dst, fs), vm}
      k64 -> {:ok, k64, emit_const_u64(n, dst, fs), %{vm | used_u64: true}}
    end
  end

  defp compile_to({:word, {:of, k}, [n]}, env, _exp, dst, _tail, fs, vm)
       when k in [:u8, :u32, :u64, :i64] do
    case nat_closed(n) do
      {:ok, v} ->
        compile_to({:word, {:lit, k, v}, []}, env, k, dst, nil, fs, vm)

      :error ->
        saved = fs.cur

        with {:ok, s, _nty, fs, vm} <- compile_to_slot(n, env, :nat, fs, vm) do
          case k do
            :u8 ->
              fs = emit_unop_to_dst(@un_u8_mask, s, 1, dst, fs)
              {:ok, :u8, restore_slot(fs, saved), vm}

            :u32 ->
              fs = emit_move_to_dst(s, 1, dst, fs)
              {:ok, :u32, restore_slot(fs, saved), vm}

            k64 ->
              fs = emit_unop_to_dst(@un_u32_to_u64, s, 2, dst, fs)
              {:ok, k64, restore_slot(fs, saved), %{vm | used_u64: true}}
          end
        end
    end
  end

  defp compile_to({:toi64, n}, env, exp, dst, tail, fs, vm),
    do: compile_to({:word, {:of, :i64}, [n]}, env, exp, dst, tail, fs, vm)

  defp compile_to({:word, :none, []}, _env, {:opt, k} = exp, dst, _tail, fs, vm) do
    w = Structured.type_words(exp)

    vm =
      if k in [:u64, :i64],
        do: %{vm | used_opt_u64: true, used_u64: true},
        else: %{vm | used_opt_u32: true}

    case dst do
      {tag, d} when tag in [:slot, :raw] ->
        {:ok, exp, emit_i(fs, {:zero, d, w}), vm}

      :ret ->
        saved = fs.cur
        {tmp, fs} = alloc_slot(fs, w)
        fs = fs |> emit_i({:zero, tmp, w}) |> emit_i({:ret, tmp, w})
        {:ok, exp, restore_slot(fs, saved), vm}

      {:ret_off, off} ->
        saved = fs.cur
        {tmp, fs} = alloc_slot(fs, w)
        fs = fs |> emit_i({:zero, tmp, w}) |> emit_i({:store_roff, off, tmp, w, 0})
        {:ok, exp, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, :some, [x]}, env, exp, dst, _tail, fs, vm) do
    inner_exp =
      case exp do
        {:opt, k} -> k
        _ -> nil
      end

    saved = fs.cur

    with {:ok, s, k, fs, vm} <- compile_to_slot(x, env, inner_exp, fs, vm) do
      oty = {:opt, k}
      w = Structured.type_words(oty)

      vm =
        if k in [:u64, :i64],
          do: %{vm | used_opt_u64: true, used_u64: true},
          else: %{vm | used_opt_u32: true}

      {target_slot, finish_kind, fs} =
        case dst do
          {tag, d} when tag in [:slot, :raw] ->
            {d, :none, fs}

          :ret ->
            {t, fs2} = alloc_slot(fs, w)
            {t, :ret, fs2}

          {:ret_off, off} ->
            {t, fs2} = alloc_slot(fs, w)
            {t, {:roff, off}, fs2}
        end

      fs = emit_const_u32(1, {:slot, target_slot}, fs)

      fs =
        case k do
          :u8 -> emit_i(fs, {:unop, target_slot + 1, @un_u8_mask, s})
          :u32 -> emit_i(fs, {:mov, target_slot + 1, s})
          _ -> emit_i(fs, {:mov2, target_slot + 1, s})
        end

      fs =
        case finish_kind do
          :none -> fs
          :ret -> emit_i(fs, {:ret, target_slot, w})
          {:roff, off} -> emit_i(fs, {:store_roff, off, target_slot, w, 0})
        end

      {:ok, oty, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, {:cast, dst_k}, [x]}, env, _exp, dst, _tail, fs, vm)
       when dst_k in [:u8, :u32, :u64, :i64] do
    saved = fs.cur

    with {:ok, s, src_k, fs, vm} <- compile_to_slot(x, env, nil, fs, vm) do
      {fs, vm} =
        case {src_k, dst_k} do
          {k, k} ->
            {emit_move_to_dst(s, Structured.type_words(k), dst, fs), vm}

          {src, :u8} when src in [:u32, :u8, :u64, :i64] ->
            {emit_unop_to_dst(@un_u8_mask, s, 1, dst, fs), vm}

          {:u8, :u32} ->
            {emit_unop_to_dst(@un_u8_mask, s, 1, dst, fs), vm}

          {src, :u32} when src in [:u64, :i64] ->
            {emit_move_to_dst(s, 1, dst, fs), vm}

          {:u8, d64} when d64 in [:u64, :i64] ->
            {emit_unop_to_dst(@un_u8_to_u64, s, 2, dst, fs), %{vm | used_u64: true}}

          {:u32, d64} when d64 in [:u64, :i64] ->
            {emit_unop_to_dst(@un_u32_to_u64, s, 2, dst, fs), %{vm | used_u64: true}}

          {:u64, :i64} ->
            {emit_move_to_dst(s, 2, dst, fs), %{vm | used_u64: true}}

          {:i64, :u64} ->
            {emit_move_to_dst(s, 2, dst, fs), %{vm | used_u64: true}}
        end

      {:ok, dst_k, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, :not, [x]}, env, exp, dst, _tail, fs, vm) do
    saved = fs.cur

    with {:ok, s, k, fs, vm} <- compile_to_slot(x, env, exp, fs, vm) do
      case k do
        :u8 ->
          {:ok, :u8, restore_slot(emit_unop_to_dst(@un_u8_not, s, 1, dst, fs), saved), vm}

        :u32 ->
          {:ok, :u32, restore_slot(emit_unop_to_dst(@un_u32_not, s, 1, dst, fs), saved), vm}

        k64 when k64 in [:u64, :i64] ->
          vm = %{vm | used_u64: true}
          {:ok, k64, restore_slot(emit_unop_to_dst(@un_u64_not, s, 2, dst, fs), saved), vm}
      end
    end
  end

  defp compile_to({:word, op, [x, y]}, env, exp, dst, _tail, fs, vm)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    saved = fs.cur

    with {:ok, s1, k1, fs, vm} <- compile_to_slot(x, env, exp, fs, vm),
         {:ok, s2, _k2, fs, vm} <- compile_to_slot(y, env, k1, fs, vm) do
      {fs, vm} = emit_word_bin(op, k1, s1, s2, dst, fs, vm)
      {:ok, k1, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, op, [x, y]}, env, _exp, dst, _tail, fs, vm)
       when op in [:eq, :lt, :le] do
    saved = fs.cur

    with {:ok, s1, k1, fs, vm} <- compile_to_slot(x, env, nil, fs, vm),
         {:ok, s2, _k2, fs, vm} <- compile_to_slot(y, env, k1, fs, vm) do
      {fs, vm} = emit_word_cmp(op, k1, s1, s2, dst, fs, vm)
      {:ok, :wbool, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, op, [x, y]}, env, _exp, dst, _tail, fs, vm) when op in [:div, :rem] do
    saved = fs.cur

    with {:ok, s1, k1, fs, vm} <- compile_to_slot(x, env, nil, fs, vm),
         {:ok, s2, _k2, fs, vm} <- compile_to_slot(y, env, k1, fs, vm) do
      {fs, vm} = emit_word_divrem(op, k1, s1, s2, dst, fs, vm)
      {:ok, {:opt, k1}, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:word, op, [x, amt]}, env, exp, dst, _tail, fs, vm) when op in [:shl, :shr] do
    saved = fs.cur

    with {:ok, s1, k, fs, vm} <- compile_to_slot(x, env, exp, fs, vm),
         {:ok, s2, _aty, fs, vm} <- compile_to_slot(amt, env, :nat, fs, vm) do
      {fs, vm} = emit_word_shift(op, k, s1, s2, dst, fs, vm)
      {:ok, k, restore_slot(fs, saved), vm}
    end
  end

  defp compile_to({:f32, {:flit, bits}, []}, _env, _exp, dst, _tail, fs, vm)
       when is_integer(bits),
       do: {:ok, :f32, emit_const_u32(bits, dst, fs), %{vm | used_f32: true}}

  defp compile_to({:f32, op, [x]}, env, _exp, dst, _tail, fs, vm) when op in [:fneg, :frsqrt] do
    saved = fs.cur

    with {:ok, s, :f32, fs, vm} <- compile_to_slot(x, env, :f32, fs, vm) do
      sub = if op == :fneg, do: @un_f32_neg, else: @un_f32_rsqrt
      fs = emit_unop_to_dst(sub, s, 1, dst, fs)
      {:ok, :f32, restore_slot(fs, saved), %{vm | used_f32: true}}
    end
  end

  defp compile_to({:f32, op, [x, y]}, env, _exp, dst, _tail, fs, vm)
       when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] do
    saved = fs.cur

    with {:ok, s1, :f32, fs, vm} <- compile_to_slot(x, env, :f32, fs, vm),
         {:ok, s2, :f32, fs, vm} <- compile_to_slot(y, env, :f32, fs, vm) do
      sub =
        case op do
          :fadd -> @b32_f32_add
          :fsub -> @b32_f32_sub
          :fmul -> @b32_f32_mul
          :fdiv -> @b32_f32_div
          :fmin -> @b32_f32_min
          :fmax -> @b32_f32_max
          :flt -> @b32_f32_flt
          :fle -> @b32_f32_fle
        end

      rty = if op in [:flt, :fle], do: :wbool, else: :f32
      fs = emit_binop32_to_dst(sub, s1, s2, 1, dst, fs)
      {:ok, rty, restore_slot(fs, saved), %{vm | used_f32: true}}
    end
  end

  defp compile_to({:pair, a, b} = pair_term, env, exp, dst, _tail, fs, vm) do
    {ea, eb} =
      case exp do
        {:pair, ta, tb} -> {ta, tb}
        _ -> {nil, nil}
      end

    with {:ok, ta} <- infer_ty(a, env, ea, vm),
         {:ok, tb} <- infer_ty(b, env, eb, vm) do
      pty = {:pair, ta, tb}
      wa = Structured.type_words(ta)
      w = wa + Structured.type_words(tb)

      if w <= @max_slot_enc and all_zero_const?(pair_term, env, vm.ctx) do
        {:ok, pty, emit_zero_to_dst(pty, dst, fs), vm}
      else
        case dst do
          {:raw, d} ->
            with {:ok, _, fs, vm} <- compile_to(a, env, ta, {:raw, d}, nil, fs, vm),
                 {:ok, _, fs, vm} <- compile_to(b, env, tb, {:raw, d + wa}, nil, fs, vm) do
              {:ok, pty, fs, vm}
            end

          {:slot, d} ->
            if Structured.arena_ty?(pty) do
              {buf, fs} = alloc_slot(fs, w)

              with {:ok, _, fs, vm} <- compile_to(a, env, ta, {:raw, buf}, nil, fs, vm),
                   {:ok, _, fs, vm} <- compile_to(b, env, tb, {:raw, buf + wa}, nil, fs, vm) do
                fs = emit_i(fs, {:addr, d, buf})
                {:ok, pty, fs, vm}
              end
            else
              with {:ok, _, fs, vm} <- compile_to(a, env, ta, {:raw, d}, nil, fs, vm),
                   {:ok, _, fs, vm} <- compile_to(b, env, tb, {:raw, d + wa}, nil, fs, vm) do
                {:ok, pty, fs, vm}
              end
            end

          :ret ->
            saved = fs.cur
            {tmp, fs} = alloc_slot(fs, w)

            with {:ok, _, fs, vm} <- compile_to(a, env, ta, {:raw, tmp}, nil, fs, vm),
                 {:ok, _, fs, vm} <- compile_to(b, env, tb, {:raw, tmp + wa}, nil, fs, vm) do
              fs = emit_i(fs, {:ret, tmp, w})
              {:ok, pty, restore_slot(fs, saved), vm}
            end

          {:ret_off, off} ->
            saved = fs.cur
            {tmp, fs} = alloc_slot(fs, w)

            with {:ok, _, fs, vm} <- compile_to(a, env, ta, {:raw, tmp}, nil, fs, vm),
                 {:ok, _, fs, vm} <- compile_to(b, env, tb, {:raw, tmp + wa}, nil, fs, vm) do
              fs = emit_i(fs, {:store_roff, off, tmp, w, 0})
              {:ok, pty, restore_slot(fs, saved), vm}
            end
        end
      end
    end
  end

  defp compile_to({:letp, scrut, a, b, body} = term, env, exp, dst, tail, fs, vm) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      saved = f0.cur

      with {:ok, s, {:pair, ta, tb} = pty, f1, v1} <- compile_to_slot(scrut, env, nil, f0, v0) do
        wa = Structured.type_words(ta)
        wb = Structured.type_words(tb)
        scrut_prov = expr_prov(scrut, env, v1)

        env2 =
          if Structured.arena_ty?(pty) do
            env
            |> bind_arena_field(a, s, 0, ta, sub_prov(scrut_prov, 0, wa))
            |> bind_arena_field(b, s, wa, tb, sub_prov(scrut_prov, wa, wa + wb))
          else
            env
            |> maybe_bind_slot(a, s, ta, :fresh)
            |> maybe_bind_slot(b, s + wa, tb, :fresh)
          end

        with {:ok, rty, f2, v2} <- compile_to(body, env2, exp, d2, t2, f1, v1) do
          {:ok, rty, restore_slot(f2, saved), v2}
        end
      end
    end)
  end

  defp compile_to({:mwbool, scrut, _mv, _mot, branches} = term, env, exp, dst, tail, fs, vm) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      with {_, [], tbody} <-
             Enum.find(branches, fn {c, _, _} -> c == "wtrue" end) || {:error, "missing wtrue"},
           {_, [], fbody} <-
             Enum.find(branches, fn {c, _, _} -> c == "wfalse" end) || {:error, "missing wfalse"} do
        saved = f0.cur

        with {:ok, cond_s, :wbool, f1, v1} <- compile_to_slot(scrut, env, :wbool, f0, v0) do
          compile_branch_if(cond_s, tbody, env, fbody, env, exp, d2, t2, saved, f1, v1)
        end
      end
    end)
  end

  defp compile_to({:mopt, scrut, _mv, _mot, branches} = term, env, exp, dst, tail, fs, vm) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      with {_, [vname], sbody} <-
             Enum.find(branches, fn {c, _, _} -> c == "wsome" end) || {:error, "missing wsome"},
           {_, [], nbody} <-
             Enum.find(branches, fn {c, _, _} -> c == "wnone" end) || {:error, "missing wnone"} do
        saved = f0.cur

        with {:ok, opt_s, {:opt, k}, f1, v1} <- compile_to_slot(scrut, env, nil, f0, v0) do
          env_some = maybe_bind_slot(env, vname, opt_s + 1, k)
          compile_branch_if(opt_s, sbody, env_some, nbody, env, exp, d2, t2, saved, f1, v1)
        end
      end
    end)
  end

  defp compile_to(
         {:mnat, scrut, _mv, _mot, zbody, pred_name, sbody} = term,
         env,
         exp,
         dst,
         tail,
         fs,
         vm
       ) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      saved = f0.cur

      with {:ok, ns, _sty, f1, v1} <- compile_to_slot(scrut, env, :nat, f0, v0) do
        case collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
          {:ok, cases, default_body} ->
            compile_mnat_switch(ns, cases, default_body, env, exp, d2, t2, saved, f1, v1)

          :no ->
            {suc_lbl, v1} = fresh_label(v1)
            {end_lbl, v1} = fresh_label(v1)
            f1 = emit_i(f1, {:jnz, ns, suc_lbl})
            branch_cur = f1.cur

            with {:ok, zty, f2, v2} <- compile_to(zbody, env, exp, d2, t2, f1, v1) do
              f2 = if d2 == :ret, do: f2, else: emit_i(f2, {:jmp, end_lbl})
              f2 = restore_slot(f2, branch_cur)
              f2 = emit_i(f2, {:label, suc_lbl})

              {env_suc, f2} =
                if pred_name == "_" do
                  {env, f2}
                else
                  {ps, f3} = alloc_slot(f2, 1)
                  f3 = emit_i(f3, {:unop, ps, @un_u32_pred, ns})
                  {put_env(env, pred_name, {:slot, ps, :nat}, :fresh), f3}
                end

              with {:ok, _sty, f4, v4} <- compile_to(sbody, env_suc, exp, d2, t2, f2, v2) do
                f4 = if d2 == :ret, do: f4, else: emit_i(f4, {:label, end_lbl})
                {:ok, zty, restore_slot(f4, saved), v4}
              end
            end
        end
      end
    end)
  end

  defp compile_to({:munit, scrut, _mv, _mot, ubody} = term, env, exp, dst, tail, fs, vm) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      saved = f0.cur

      with {:ok, _s, :unit, f1, v1} <- compile_to_slot(scrut, env, :unit, f0, v0),
           f1 = restore_slot(f1, saved),
           {:ok, rty, f2, v2} <- compile_to(ubody, env, exp, d2, t2, f1, v1) do
        {:ok, rty, f2, v2}
      end
    end)
  end

  defp compile_to({:mdata, scrut, _mv, _mot, branches} = term, env, exp, dst, tail, fs, vm) do
    maybe_box_arena_compound(term, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
      saved = f0.cur

      with {:ok, s, sty, f1, v1} <- compile_to_slot(scrut, env, nil, f0, v0) do
        case sty do
          {:struct, _name, cname, fields} ->
            case Enum.find(branches, fn {c, _, _} -> c == cname end) do
              {_, binders, body} ->
                %{ctor: ctor} = Map.fetch!(v1.ctx.ctors, cname)
                live_mask = ctor_live_mask(ctor)

                with {:ok, _live, active_by_name, all_names} <-
                       extract_pattern_binders(binders, live_mask, fields) do
                  field_offs = raw_field_offsets(fields)
                  is_arena? = Structured.arena_ty?(sty)
                  scrut_prov = if is_arena?, do: expr_prov(scrut, env, v1), else: :fresh

                  env2 =
                    env
                    |> delete_shadowed_names(all_names)
                    |> then(fn e ->
                      Enum.reduce(active_by_name, e, fn {bname, li}, acc ->
                        {_fn, fty} = Enum.at(fields, li)
                        off = Enum.at(field_offs, li)

                        if is_arena? do
                          fw = Structured.type_words(fty)

                          bind_arena_field(
                            acc,
                            bname,
                            s,
                            off,
                            fty,
                            sub_prov(scrut_prov, off, off + fw)
                          )
                        else
                          put_env(acc, bname, {:slot, s + off, fty}, :fresh)
                        end
                      end)
                    end)

                  with {:ok, rty, f2, v2} <- compile_to(body, env2, exp, d2, t2, f1, v1) do
                    {:ok, rty, restore_slot(f2, saved), v2}
                  end
                end

              nil ->
                {:error, "missing branch for #{cname}"}
            end

          {:enum, _name, ctors} ->
            compile_enum_switch(s, ctors, branches, env, exp, d2, t2, saved, f1, v1)
        end
      end
    end)
  end

  defp compile_to({:app, _, _} = app, env, exp, dst, tail, fs, vm) do
    case collect_apps(app, []) do
      {{:lam, _, _, _, _} = lam, args} ->
        maybe_box_arena_compound(app, env, exp, dst, tail, fs, vm, fn d2, t2, f0, v0 ->
          compile_applied_lams(lam, args, env, exp, d2, t2, f0, v0)
        end)

      {{:var, name}, args} ->
        compile_named_app(name, args, env, exp, dst, tail, fs, vm)

      {{:def, name}, args} ->
        compile_named_app(name, args, env, exp, dst, tail, fs, vm)

      _ ->
        {:error, "higher-order application is outside the WGSL VM"}
    end
  end

  defp compile_to(other, _env, _exp, _dst, _tail, _fs, _vm) do
    {:error, "unsupported term in WGSL VM: #{inspect(other)}"}
  end

  defp compile_env_binding({:slot, s, ty}, dst, fs, vm) do
    if Structured.arena_ty?(ty) do
      w = Structured.type_words(ty)

      fs =
        case dst do
          {:slot, d} -> if d == s, do: fs, else: emit_i(fs, {:mov, d, s})
          {:raw, d} -> emit_load_ptr_insns(fs, d, s, 0, w)
          :ret -> emit_i(fs, {:ret_ptr, s, w})
          {:ret_off, off} -> emit_i(fs, {:store_roff, off, s, w, 1})
        end

      {:ok, ty, fs, vm}
    else
      {:ok, ty, emit_move_to_dst(s, Structured.type_words(ty), dst, fs), vm}
    end
  end

  defp compile_env_binding({:index_slot, s, ty}, dst, fs, vm) do
    {:ok, ty, emit_move_to_dst(s, Structured.type_words(ty), dst, fs), vm}
  end

  defp compile_env_binding({:ptr_field_ref, ptr_slot, off, ty}, dst, fs, vm) do
    w = Structured.type_words(ty)

    fs =
      case dst do
        {:slot, d} ->
          if off == 0 do
            if d == ptr_slot, do: fs, else: emit_i(fs, {:mov, d, ptr_slot})
          else
            emit_i(fs, {:add_imm, d, ptr_slot, off})
          end

        {:raw, d} ->
          emit_load_ptr_insns(fs, d, ptr_slot, off, w)

        :ret ->
          if off == 0 do
            emit_i(fs, {:ret_ptr, ptr_slot, w})
          else
            saved = fs.cur
            {t, fs} = alloc_slot(fs, 1)

            fs
            |> emit_i({:add_imm, t, ptr_slot, off})
            |> emit_i({:ret_ptr, t, w})
            |> restore_slot(saved)
          end

        {:ret_off, roff} ->
          if off == 0 do
            emit_i(fs, {:store_roff, roff, ptr_slot, w, 1})
          else
            saved = fs.cur
            {t, fs} = alloc_slot(fs, 1)

            fs
            |> emit_i({:add_imm, t, ptr_slot, off})
            |> emit_i({:store_roff, roff, t, w, 1})
            |> restore_slot(saved)
          end
      end

    {:ok, ty, fs, vm}
  end

  defp compile_env_binding({:ptr_field_val, ptr_slot, off, ty}, dst, fs, vm) do
    w = Structured.type_words(ty)

    fs =
      case dst do
        {tag, d} when tag in [:slot, :raw] ->
          emit_load_ptr_insns(fs, d, ptr_slot, off, w)

        :ret ->
          saved = fs.cur
          {t, fs} = alloc_slot(fs, w)

          fs
          |> emit_load_ptr_insns(t, ptr_slot, off, w)
          |> emit_i({:ret, t, w})
          |> restore_slot(saved)

        {:ret_off, roff} ->
          saved = fs.cur
          {t, fs} = alloc_slot(fs, w)

          fs
          |> emit_load_ptr_insns(t, ptr_slot, off, w)
          |> emit_i({:store_roff, roff, t, w, 0})
          |> restore_slot(saved)
      end

    {:ok, ty, fs, vm}
  end

  defp bind_arena_field(env, "_", _ptr_slot, _off, _fty, _prov), do: env

  defp bind_arena_field(env, name, ptr_slot, off, fty, prov) do
    if Structured.arena_ty?(fty) do
      put_env(env, name, {:ptr_field_ref, ptr_slot, off, fty}, prov)
    else
      put_env(env, name, {:ptr_field_val, ptr_slot, off, fty}, prov)
    end
  end

  # ---------------------------------------------------------------------
  # Control-flow & application helpers
  # ---------------------------------------------------------------------

  defp compile_branch_if(cond_s, tbody, tenv, fbody, fenv, exp, dst, tail, saved, fs, vm) do
    {else_lbl, vm} = fresh_label(vm)
    {end_lbl, vm} = fresh_label(vm)
    fs = emit_i(fs, {:jz, cond_s, else_lbl})
    branch_cur = fs.cur

    with {:ok, tty, fs, vm} <- compile_to(tbody, tenv, exp, dst, tail, fs, vm) do
      fs = if dst == :ret, do: fs, else: emit_i(fs, {:jmp, end_lbl})
      fs = restore_slot(fs, branch_cur)
      fs = emit_i(fs, {:label, else_lbl})

      with {:ok, _fty, fs, vm} <- compile_to(fbody, fenv, exp, dst, tail, fs, vm) do
        fs = if dst == :ret, do: fs, else: emit_i(fs, {:label, end_lbl})
        {:ok, tty, restore_slot(fs, saved), vm}
      end
    end
  end

  defp compile_mnat_switch(ns, cases, default_body, env, exp, dst, tail, saved, fs, vm) do
    count = length(cases)
    {case_lbls, vm} = alloc_labels(count, vm)
    {def_lbl, vm} = fresh_label(vm)
    {end_lbl, vm} = fresh_label(vm)

    fs = emit_i(fs, {:switch, ns, count, case_lbls ++ [def_lbl]})
    branch_cur = fs.cur

    res =
      Enum.zip(cases, case_lbls)
      |> Enum.reduce_while({:ok, nil, fs, vm}, fn {{_idx, cbody}, lbl}, {:ok, _ty, f_a, v_a} ->
        f_a = f_a |> restore_slot(branch_cur) |> emit_i({:label, lbl})

        case compile_to(cbody, env, exp, dst, tail, f_a, v_a) do
          {:ok, cty, f_b, v_b} ->
            f_b = if dst == :ret, do: f_b, else: emit_i(f_b, {:jmp, end_lbl})
            {:cont, {:ok, cty, f_b, v_b}}

          {:error, _} = err ->
            {:halt, err}
        end
      end)

    with {:ok, rty, fs, vm} <- res do
      fs = fs |> restore_slot(branch_cur) |> emit_i({:label, def_lbl})

      with {:ok, dty, fs, vm} <- compile_to(default_body, env, exp, dst, tail, fs, vm) do
        fs = if dst == :ret, do: fs, else: emit_i(fs, {:label, end_lbl})
        {:ok, rty || dty, restore_slot(fs, saved), vm}
      end
    end
  end

  defp compile_enum_switch(es, ctors, branches, env, exp, dst, tail, saved, fs, vm) do
    case ctors do
      [only] ->
        case Enum.find(branches, fn {c, _, _} -> c == only end) do
          {_, [], body} ->
            with {:ok, rty, fs, vm} <- compile_to(body, env, exp, dst, tail, fs, vm) do
              {:ok, rty, restore_slot(fs, saved), vm}
            end

          _ ->
            {:error, "missing branch for #{only}"}
        end

      _ ->
        n = length(ctors)
        {lbls, vm} = alloc_labels(n, vm)
        {end_lbl, vm} = fresh_label(vm)
        table_lbls = lbls ++ [List.last(lbls)]
        fs = emit_i(fs, {:switch, es, n, table_lbls})
        branch_cur = fs.cur

        res =
          Enum.zip(ctors, lbls)
          |> Enum.reduce_while({:ok, nil, fs, vm}, fn {cname, lbl}, {:ok, _ty, f_a, v_a} ->
            case Enum.find(branches, fn {c, _, _} -> c == cname end) do
              {_, [], body} ->
                f_a = f_a |> restore_slot(branch_cur) |> emit_i({:label, lbl})

                case compile_to(body, env, exp, dst, tail, f_a, v_a) do
                  {:ok, cty, f_b, v_b} ->
                    f_b = if dst == :ret, do: f_b, else: emit_i(f_b, {:jmp, end_lbl})
                    {:cont, {:ok, cty, f_b, v_b}}

                  {:error, _} = err ->
                    {:halt, err}
                end

              _ ->
                {:halt, {:error, "missing branch for #{cname}"}}
            end
          end)

        with {:ok, rty, fs, vm} <- res do
          fs = if dst == :ret, do: fs, else: emit_i(fs, {:label, end_lbl})
          {:ok, rty, restore_slot(fs, saved), vm}
        end
    end
  end

  defp alloc_labels(0, vm), do: {[], vm}

  defp alloc_labels(n, vm) do
    Enum.map_reduce(1..n, vm, fn _, v -> fresh_label(v) end)
  end

  defp compile_applied_lams(lam, args, env, exp, dst, tail, fs, vm) do
    with {:ok, binds, body} <- peel_lams(lam, args, []) do
      saved = fs.cur

      res =
        Enum.reduce_while(binds, {:ok, [], fs, vm}, fn {qty, ty_ast, bname, arg_ast},
                                                       {:ok, bound, f_a, v_a} ->
          if erased_qty?(qty) do
            {:cont, {:ok, bound ++ [{:erased, bname}], f_a, v_a}}
          else
            with {:ok, bty} <- Structured.resolve_ty(ty_ast, v_a.ctx) do
              sw = slot_words(bty)
              {s, f_a} = alloc_slot(f_a, sw)
              aprov = expr_prov(arg_ast, env, v_a)

              case compile_to(arg_ast, env, bty, {:slot, s}, nil, f_a, v_a) do
                {:ok, _aty, f_b, v_b} ->
                  {:cont, {:ok, bound ++ [{:live, bname, s, bty, aprov}], f_b, v_b}}

                {:error, _} = err ->
                  {:halt, err}
              end
            else
              {:error, _} = err -> {:halt, err}
            end
          end
        end)

      with {:ok, bound, fs, vm} <- res do
        env2 =
          Enum.reduce(bound, env, fn
            {:erased, "_"}, acc -> acc
            {:erased, bname}, acc -> del_env(acc, bname)
            {:live, "_", _s, _ty, _aprov}, acc -> acc
            {:live, bname, s, ty, aprov}, acc -> put_env(acc, bname, {:slot, s, ty}, aprov)
          end)

        with {:ok, rty, fs, vm} <- compile_to(body, env2, exp, dst, tail, fs, vm) do
          {:ok, rty, restore_slot(fs, saved), vm}
        end
      end
    end
  end

  defp compile_named_app("fin32", [_n, i], env, _exp, dst, _tail, fs, vm) do
    case unwrap_ann(i) do
      {:var, vname} ->
        case Map.get(env, vname) do
          {:index_slot, s, :u32} ->
            {:ok, :u32, emit_move_to_dst(s, 1, dst, fs), vm}

          _ ->
            {:error, "unsupported fin32 in WGSL VM"}
        end

      _ ->
        {:error, "unsupported fin32 in WGSL VM"}
    end
  end

  defp compile_named_app("fst", [arg], env, _exp, dst, _tail, fs, vm) do
    compile_pair_proj(:fst, arg, env, dst, fs, vm)
  end

  defp compile_named_app("snd", [arg], env, _exp, dst, _tail, fs, vm) do
    compile_pair_proj(:snd, arg, env, dst, fs, vm)
  end

  defp compile_named_app(name, args, env, exp, dst, tail, fs, vm) do
    case Map.fetch(vm.ctx.nat_prims, name) do
      {:ok, op} ->
        compile_nat_prim(op, args, env, dst, fs, vm)

      :error ->
        cond do
          Map.has_key?(vm.ctx.ctors, name) ->
            compile_ctor_app(name, args, env, dst, fs, vm)

          Map.has_key?(vm.ctx.runs, name) ->
            compile_def_call(name, args, env, exp, dst, tail, fs, vm)

          true ->
            {:error, "unknown call #{name} in WGSL VM"}
        end
    end
  end

  defp compile_pair_proj(which, arg, env, dst, fs, vm) do
    with {:ok, {:pair, ta, tb} = pty} <- infer_ty(arg, env, nil, vm) do
      {fty, off} =
        case which do
          :fst -> {ta, 0}
          :snd -> {tb, Structured.type_words(ta)}
        end

      if Structured.arena_ty?(pty) do
        fw = Structured.type_words(fty)

        cond do
          Structured.arena_ty?(fty) ->
            case dst do
              {:slot, d} ->
                if env_var_term?(arg, env) do
                  saved = fs.cur

                  with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
                    fs =
                      if off == 0 do
                        if d == p, do: fs, else: emit_i(fs, {:mov, d, p})
                      else
                        emit_i(fs, {:add_imm, d, p, off})
                      end

                    {:ok, fty, restore_slot(fs, saved), vm}
                  end
                else
                  {buf, fs} = alloc_slot(fs, fw)
                  saved = fs.cur

                  with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
                    fs =
                      fs
                      |> emit_load_ptr_insns(buf, p, off, fw)
                      |> emit_i({:addr, d, buf})
                      |> restore_slot(saved)

                    {:ok, fty, fs, vm}
                  end
                end

              {:raw, d} ->
                saved = fs.cur

                with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
                  fs = fs |> emit_load_ptr_insns(d, p, off, fw) |> restore_slot(saved)
                  {:ok, fty, fs, vm}
                end

              :ret ->
                saved = fs.cur

                with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
                  fs =
                    if off == 0 do
                      emit_i(fs, {:ret_ptr, p, fw})
                    else
                      {t, fs} = alloc_slot(fs, 1)
                      fs |> emit_i({:add_imm, t, p, off}) |> emit_i({:ret_ptr, t, fw})
                    end

                  {:ok, fty, restore_slot(fs, saved), vm}
                end

              {:ret_off, roff} ->
                saved = fs.cur

                with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
                  fs =
                    if off == 0 do
                      emit_i(fs, {:store_roff, roff, p, fw, 1})
                    else
                      {t, fs} = alloc_slot(fs, 1)
                      fs |> emit_i({:add_imm, t, p, off}) |> emit_i({:store_roff, roff, t, fw, 1})
                    end

                  {:ok, fty, restore_slot(fs, saved), vm}
                end
            end

          true ->
            saved = fs.cur

            with {:ok, p, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
              fs =
                case dst do
                  {tag, d} when tag in [:slot, :raw] ->
                    emit_load_ptr_insns(fs, d, p, off, fw)

                  :ret ->
                    {t, fs} = alloc_slot(fs, fw)
                    fs |> emit_load_ptr_insns(t, p, off, fw) |> emit_i({:ret, t, fw})

                  {:ret_off, roff} ->
                    {t, fs} = alloc_slot(fs, fw)

                    fs
                    |> emit_load_ptr_insns(t, p, off, fw)
                    |> emit_i({:store_roff, roff, t, fw, 0})
                end

              {:ok, fty, restore_slot(fs, saved), vm}
            end
        end
      else
        saved = fs.cur

        with {:ok, s, _pty, fs, vm} <- compile_to_slot(arg, env, pty, fs, vm) do
          fs = emit_move_to_dst(s + off, Structured.type_words(fty), dst, fs)
          {:ok, fty, restore_slot(fs, saved), vm}
        end
      end
    end
  end

  defp env_var_term?(term, env) do
    case unwrap_ann(term) do
      {:var, name} -> Map.has_key?(env, name)
      _ -> false
    end
  end

  defp compile_nat_prim(:pred, [arg], env, dst, fs, vm) do
    saved = fs.cur

    with {:ok, s, _ty, fs, vm} <- compile_to_slot(arg, env, :nat, fs, vm) do
      fs = emit_unop_to_dst(@un_u32_pred, s, 1, dst, fs)
      {:ok, :nat, restore_slot(fs, saved), vm}
    end
  end

  defp compile_nat_prim(:minus, [a, b], env, dst, fs, vm) do
    saved = fs.cur

    with {:ok, s1, _, fs, vm} <- compile_to_slot(a, env, :nat, fs, vm),
         {:ok, s2, _, fs, vm} <- compile_to_slot(b, env, :nat, fs, vm) do
      fs = emit_binop32_to_dst(@b32_nat_minus, s1, s2, 1, dst, fs)
      {:ok, :nat, restore_slot(fs, saved), vm}
    end
  end

  defp compile_nat_prim(:plus, [a, b], env, dst, fs, vm) do
    saved = fs.cur

    with {:ok, s1, _, fs, vm} <- compile_to_slot(a, env, :nat, fs, vm),
         {:ok, s2, _, fs, vm} <- compile_to_slot(b, env, :nat, fs, vm) do
      fs = emit_binop32_to_dst(@b32_u32_add, s1, s2, 1, dst, fs)
      {:ok, :nat, restore_slot(fs, saved), vm}
    end
  end

  defp compile_nat_prim(:times, [a, b], env, dst, fs, vm) do
    saved = fs.cur

    with {:ok, s1, _, fs, vm} <- compile_to_slot(a, env, :nat, fs, vm),
         {:ok, s2, _, fs, vm} <- compile_to_slot(b, env, :nat, fs, vm) do
      fs = emit_binop32_to_dst(@b32_u32_mul, s1, s2, 1, dst, fs)
      {:ok, :nat, restore_slot(fs, saved), vm}
    end
  end

  defp compile_ctor_app(cname, args, env, dst, fs, vm) do
    %{data: dname, index: idx, ctor: ctor} = Map.fetch!(vm.ctx.ctors, cname)

    with {:ok, dty} <- Structured.resolve_ty({:var, dname}, vm.ctx) do
      case dty do
        {:enum, _, _} ->
          {:ok, dty, emit_const_u32(idx, dst, fs), vm}

        {:struct, _, _, []} ->
          {:ok, dty, emit_const_u32(0, dst, fs), vm}

        {:struct, _, _, fields} ->
          live_mask = ctor_live_mask(ctor)
          live_args = filter_live(args, live_mask)
          field_offs = raw_field_offsets(fields)
          total_w = Structured.type_words(dty)

          if total_w <= @max_slot_enc and
               Enum.all?(live_args, &all_zero_const?(&1, env, vm.ctx)) do
            {:ok, dty, emit_zero_to_dst(dty, dst, fs), vm}
          else
            compile_fields_raw = fn raw_base, f0, v0 ->
              Enum.zip([live_args, fields, field_offs])
              |> Enum.reduce_while({:ok, f0, v0}, fn {arg, {_fn, fty}, off}, {:ok, f_a, v_a} ->
                case compile_to(arg, env, fty, {:raw, raw_base + off}, nil, f_a, v_a) do
                  {:ok, _, f_b, v_b} -> {:cont, {:ok, f_b, v_b}}
                  {:error, _} = err -> {:halt, err}
                end
              end)
            end

            case dst do
              {:raw, d} ->
                with {:ok, fs, vm} <- compile_fields_raw.(d, fs, vm) do
                  {:ok, dty, fs, vm}
                end

              {:slot, d} ->
                if Structured.arena_ty?(dty) do
                  {buf, fs} = alloc_slot(fs, total_w)

                  with {:ok, fs, vm} <- compile_fields_raw.(buf, fs, vm) do
                    fs = emit_i(fs, {:addr, d, buf})
                    {:ok, dty, fs, vm}
                  end
                else
                  with {:ok, fs, vm} <- compile_fields_raw.(d, fs, vm) do
                    {:ok, dty, fs, vm}
                  end
                end

              :ret ->
                if total_w >= 24 and total_w <= @max_slot_enc and
                     ret_ctor_fields_safe?(live_args, fields, field_offs, fs.mut_slot, env, vm) do
                  res =
                    Enum.zip([live_args, fields, field_offs])
                    |> Enum.reduce_while({:ok, fs, vm}, fn {arg, {_fn, fty}, off},
                                                           {:ok, f_a, v_a} ->
                      case compile_to(arg, env, fty, {:ret_off, off}, nil, f_a, v_a) do
                        {:ok, _, f_b, v_b} -> {:cont, {:ok, f_b, v_b}}
                        {:error, _} = err -> {:halt, err}
                      end
                    end)

                  with {:ok, fs, vm} <- res do
                    {:ok, dty, emit_i(fs, :ret_void), vm}
                  end
                else
                  saved = fs.cur
                  {tmp, fs} = alloc_slot(fs, total_w)

                  with {:ok, fs, vm} <- compile_fields_raw.(tmp, fs, vm) do
                    fs = emit_i(fs, {:ret, tmp, total_w})
                    {:ok, dty, restore_slot(fs, saved), vm}
                  end
                end

              {:ret_off, roff} ->
                saved = fs.cur
                {tmp, fs} = alloc_slot(fs, total_w)

                with {:ok, fs, vm} <- compile_fields_raw.(tmp, fs, vm) do
                  fs = emit_i(fs, {:store_roff, roff, tmp, total_w, 0})
                  {:ok, dty, restore_slot(fs, saved), vm}
                end
            end
          end
      end
    end
  end

  defp ret_ctor_fields_safe?(_live_args, _fields, _field_offs, nil, _env, _vm), do: true

  defp ret_ctor_fields_safe?(live_args, fields, field_offs, mut_slot, env, vm) do
    sensitive = build_sensitive_map(env, mut_slot)
    triples = Enum.zip([live_args, fields, field_offs]) |> Enum.with_index()

    Enum.all?(triples, fn {{arg_k, {_fn, fty_k}, off_k}, k} ->
      end_k = off_k + Structured.type_words(fty_k)

      # 1. No later field j > k reads mut_slot or any alias/sub-slice overlapping [off_k, end_k).
      no_later_read? =
        Enum.all?(triples, fn {{arg_j, _, _}, j} ->
          j <= k or not expr_mentions_overlap?(arg_j, sensitive, off_k, end_k)
        end)

      # 2. Field k itself safely writes to ret_dst + off_k even if ret_dst == mut_slot.
      no_later_read? and safe_mut_field_expr?(arg_k, mut_slot, off_k, end_k, sensitive, env, vm)
    end)
  end

  defp build_sensitive_map(env, mut_slot) do
    for {vname, _binding} <- env,
        is_binary(vname),
        range = prov_overlap_range(get_prov(env, vname), mut_slot),
        range != nil,
        into: %{} do
      {vname, range}
    end
  end

  defp prov_overlap_range(:fresh, _mut_slot), do: nil
  defp prov_overlap_range(:unknown, _mut_slot), do: :all
  defp prov_overlap_range({:root, r, :any}, mut_slot) when r == mut_slot, do: :all
  defp prov_overlap_range({:root, r, {a, b}}, mut_slot) when r == mut_slot, do: {a, b}
  defp prov_overlap_range({:root, _other, _}, _mut_slot), do: nil

  defp prov_disjoint_from_slot?(:fresh, _slot), do: true
  defp prov_disjoint_from_slot?({:root, r, _}, slot) when r != slot, do: true
  defp prov_disjoint_from_slot?(_, _slot), do: false

  defp prov_overlaps_range?(prov, mut_slot, s, e) do
    case prov_overlap_range(prov, mut_slot) do
      nil -> false
      range -> range_overlaps?(range, s, e)
    end
  end

  defp range_overlaps?(:all, _s, _e), do: true
  defp range_overlaps?({a, b}, s, e), do: a < e and s < b

  defp expr_mentions_overlap?(term, sensitive, s, e) do
    Enum.any?(sensitive, fn {vname, range} ->
      range_overlaps?(range, s, e) and mentions_var?(vname, term)
    end)
  end

  defp safe_mut_field_expr?(term, mut_slot, off_k, end_k, sensitive, env, vm) do
    if not expr_mentions_overlap?(term, sensitive, off_k, end_k) do
      true
    else
      case unwrap_ann(term) do
        {:var, vname} ->
          case Map.get(env, vname) do
            {_, _, ty} ->
              Structured.arena_ty?(ty) and
                get_prov(env, vname) == {:root, mut_slot, {off_k, end_k}}

            {_, _, _, ty} ->
              Structured.arena_ty?(ty) and
                get_prov(env, vname) == {:root, mut_slot, {off_k, end_k}}

            _ ->
              false
          end

        {:mwbool, _s, _mv, _mot, branches} ->
          Enum.all?(branches, fn {_, _, b} ->
            safe_mut_field_expr?(b, mut_slot, off_k, end_k, sensitive, env, vm)
          end)

        {:mopt, _s, _mv, _mot, branches} ->
          # `wsome` binds a non-arena scalar copied into a fresh slot before branch execution.
          Enum.all?(branches, fn {_, bs, b} ->
            env2 = Enum.reduce(bs, env, &del_env(&2, &1))
            sens2 = Enum.reduce(bs, sensitive, &Map.delete(&2, &1))
            safe_mut_field_expr?(b, mut_slot, off_k, end_k, sens2, env2, vm)
          end)

        {:mdata, scrut, _mv, _mot, branches} ->
          case infer_ty(scrut, env, nil, vm) do
            {:ok, {:enum, _, _}} ->
              Enum.all?(branches, fn {_, _, b} ->
                safe_mut_field_expr?(b, mut_slot, off_k, end_k, sensitive, env, vm)
              end)

            {:ok, {:struct, _, cname, fields} = sty} ->
              case Enum.find(branches, fn {c, _, _} -> c == cname end) do
                {_, binders, body} ->
                  %{ctor: ctor} = Map.fetch!(vm.ctx.ctors, cname)

                  case extract_pattern_binders(binders, ctor_live_mask(ctor), fields) do
                    {:ok, _live, active_by_name, all_names} ->
                      field_offs = raw_field_offsets(fields)
                      is_arena? = Structured.arena_ty?(sty)
                      scrut_prov = if is_arena?, do: expr_prov(scrut, env, vm), else: :fresh

                      env2 =
                        env
                        |> delete_shadowed_names(all_names)
                        |> then(fn e ->
                          Enum.reduce(active_by_name, e, fn {bname, li}, acc ->
                            {_fn, fty} = Enum.at(fields, li)
                            off = Enum.at(field_offs, li)

                            if is_arena? do
                              fw = Structured.type_words(fty)

                              put_env(
                                acc,
                                bname,
                                {:ptr_field_ref, -1, off, fty},
                                sub_prov(scrut_prov, off, off + fw)
                              )
                            else
                              put_env(acc, bname, {:slot, -1, fty}, :fresh)
                            end
                          end)
                        end)

                      sens2 = build_sensitive_map(env2, mut_slot)
                      safe_mut_field_expr?(body, mut_slot, off_k, end_k, sens2, env2, vm)

                    _ ->
                      false
                  end

                nil ->
                  false
              end

            _ ->
              false
          end

        {:app, _, _} = app ->
          case collect_apps(app, []) do
            {{head_tag, cname}, cargs} when head_tag in [:var, :def] ->
              case lookup_mut_meta(cname, vm) do
                %{mut_param: mut_idx, live_mask: mask, params: params} ->
                  clive = filter_live(cargs, mask)

                  length(clive) == length(params) and
                    expr_prov(Enum.at(clive, mut_idx), env, vm) ==
                      {:root, mut_slot, {off_k, end_k}} and
                    clive
                    |> Enum.zip(params)
                    |> Enum.with_index()
                    |> Enum.all?(fn {{ca, {_cpn, cpty}}, ci} ->
                      ci == mut_idx or not Structured.arena_ty?(cpty) or
                        not prov_overlaps_range?(expr_prov(ca, env, vm), mut_slot, off_k, end_k)
                    end)

                nil ->
                  false
              end

            _ ->
              false
          end

        _ ->
          false
      end
    end
  end

  defp ret_dst_call_safe?(cname, live_args, params, dst, ret_w, mut_slot, env, vm) do
    {lo, hi} =
      case dst do
        :ret -> {0, ret_w}
        {:ret_off, off} -> {off, off + ret_w}
      end

    all_arena_disjoint? =
      Enum.zip(live_args, params)
      |> Enum.all?(fn {ca, {_cpn, cpty}} ->
        not Structured.arena_ty?(cpty) or
          not prov_overlaps_range?(expr_prov(ca, env, vm), mut_slot, lo, hi)
      end)

    if all_arena_disjoint? do
      true
    else
      case lookup_mut_meta(cname, vm) do
        %{mut_param: mut_idx} when is_integer(mut_idx) ->
          length(live_args) == length(params) and
            expr_prov(Enum.at(live_args, mut_idx), env, vm) == {:root, mut_slot, {lo, hi}} and
            live_args
            |> Enum.zip(params)
            |> Enum.with_index()
            |> Enum.all?(fn {{ca, {_cpn, cpty}}, ci} ->
              ci == mut_idx or not Structured.arena_ty?(cpty) or
                not prov_overlaps_range?(expr_prov(ca, env, vm), mut_slot, lo, hi)
            end)

        _ ->
          false
      end
    end
  end

  defp lookup_mut_meta(cname, vm) do
    case Map.fetch(vm.leaf_by_name, cname) do
      {:ok, %{meta: %{mut_param: midx} = m}} when is_integer(midx) ->
        m

      _ ->
        Map.get(vm.mut_bc_fns, cname)
    end
  end

  defp env_prov_map(env), do: Map.get(env, :__prov__, %{})

  defp get_prov(env, name), do: Map.get(env_prov_map(env), name, :unknown)

  defp put_prov(env, "_", _prov), do: env

  defp put_prov(env, name, prov) do
    Map.put(env, :__prov__, Map.put(env_prov_map(env), name, prov))
  end

  defp del_prov(env, "_"), do: env

  defp del_prov(env, name) do
    Map.put(env, :__prov__, Map.delete(env_prov_map(env), name))
  end

  defp put_env(env, "_", _binding, _prov), do: env

  defp put_env(env, name, binding, prov) do
    env |> Map.put(name, binding) |> put_prov(name, prov)
  end

  defp del_env(env, "_"), do: env

  defp del_env(env, name) do
    env |> Map.delete(name) |> del_prov(name)
  end

  defp sub_prov(:fresh, _lo, _hi), do: :fresh
  defp sub_prov(:unknown, _lo, _hi), do: :unknown
  defp sub_prov({:root, r, :any}, _lo, _hi), do: {:root, r, :any}
  defp sub_prov({:root, r, {base, _end}}, lo, hi), do: {:root, r, {base + lo, base + hi}}

  defp widen_prov(:fresh), do: :fresh
  defp widen_prov(:unknown), do: :unknown
  defp widen_prov({:root, r, _}), do: {:root, r, :any}

  # Conservative, fail-closed expression provenance in `env`.
  # Returns `:fresh` only when the expression is guaranteed to evaluate into
  # newly allocated or non-pointer storage; returns `:unknown` for any form
  # whose aliasing cannot be proved statically.
  defp expr_prov(term, env, vm) do
    case unwrap_ann(term) do
      {:var, name} ->
        cond do
          Map.has_key?(env, name) -> get_prov(env, name)
          Map.has_key?(vm.ctx.ctors, name) -> :fresh
          Map.has_key?(vm.ctx.runs, name) -> :fresh
          true -> :unknown
        end

      {:def, name} ->
        if Map.has_key?(vm.ctx.runs, name), do: :fresh, else: :unknown

      :ze ->
        :fresh

      :one ->
        :fresh

      {:nat, _} ->
        :fresh

      {:su, _} ->
        :fresh

      {:word, _, _} ->
        :fresh

      {:toi64, _} ->
        :fresh

      {:f32, _, _} ->
        :fresh

      {:pair, _, _} ->
        :fresh

      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{:var, "fst"}, [arg]} ->
            case infer_ty(arg, env, nil, vm) do
              {:ok, {:pair, ta, _tb} = pty} ->
                if Structured.arena_ty?(pty),
                  do: sub_prov(expr_prov(arg, env, vm), 0, Structured.type_words(ta)),
                  else: :fresh

              _ ->
                :unknown
            end

          {{:var, "snd"}, [arg]} ->
            case infer_ty(arg, env, nil, vm) do
              {:ok, {:pair, ta, tb} = pty} ->
                if Structured.arena_ty?(pty) do
                  wa = Structured.type_words(ta)
                  wb = Structured.type_words(tb)
                  sub_prov(expr_prov(arg, env, vm), wa, wa + wb)
                else
                  :fresh
                end

              _ ->
                :unknown
            end

          {{:var, "fin32"}, _} ->
            :fresh

          {{head_tag, cname}, cargs} when head_tag in [:var, :def] ->
            cond do
              Map.has_key?(vm.ctx.nat_prims, cname) ->
                :fresh

              Map.has_key?(vm.ctx.ctors, cname) ->
                :fresh

              Map.has_key?(vm.ptr_index_fns, cname) ->
                case Map.fetch!(vm.ptr_index_fns, cname) do
                  {:ptr, _, _, _} ->
                    case fn_sig(cname, vm.ctx) do
                      {:ok, sig} ->
                        case filter_live(cargs, sig.live_mask) do
                          [arg0 | _] -> widen_prov(expr_prov(arg0, env, vm))
                          _ -> :unknown
                        end

                      _ ->
                        :unknown
                    end

                  {:load, _, _, _} ->
                    :fresh
                end

              Map.has_key?(vm.ctx.runs, cname) ->
                # Regular bytecode calls, promoted leaves, and boxed inlined calls
                # always materialize their return value into a fresh destination slot.
                :fresh

              true ->
                :unknown
            end

          _ ->
            :unknown
        end

      _ ->
        :unknown
    end
  end

  defp compile_def_call(name, args, env, _exp, dst, tail, fs, vm) do
    case tail do
      %{name: ^name, entry_lbl: entry_lbl, live_mask: mask, params: tparams} ->
        compile_self_tail_call(args, entry_lbl, mask, tparams, env, fs, vm)

      _ ->
        with {:ok, sig} <- fn_sig(name, vm.ctx) do
          live_args = filter_live(args, sig.live_mask)
          ret_w = Structured.type_words(sig.ret_ty)

          cond do
            # 0-arg zero constant function (e.g. `wZero`, `i128Zero`, `v9ZeroW`, `m9ZeroW`).
            live_args == [] and ret_w <= @max_slot_enc and
                all_zero_const?(sig.body, %{}, vm.ctx) ->
              {:ok, sig.ret_ty, emit_zero_to_dst(sig.ret_ty, dst, fs), vm}

            # Pure affine indexed arena projection or load (`m9RowW`, `epGetW`, `resEpGetW`, `v9GetW`, ...).
            Map.has_key?(vm.ptr_index_fns, name) ->
              compile_ptr_index_call(
                Map.fetch!(vm.ptr_index_fns, name),
                live_args,
                sig.params,
                env,
                dst,
                fs,
                vm
              )

            # Promoted native WGSL leaf call.
            Map.has_key?(vm.leaf_by_name, name) ->
              compile_leaf_call(
                Map.fetch!(vm.leaf_by_name, name),
                live_args,
                sig,
                env,
                dst,
                fs,
                vm
              )

            # Bytecode-level inlining of tiny non-recursive helper functions.
            # Never inline a verified mutator (must preserve its mut_slot boundary)
            # and never inline directly into a caller's potentially-aliasing ret_dst.
            inlineable_bc_fn?(name, sig, vm) and not Map.has_key?(vm.mut_bc_fns, name) and
                (fs.mut_slot == nil or not ret_dst_target?(dst)) ->
              compile_inlined_bc_call(name, live_args, sig, env, dst, fs, vm)

            # Regular bytecode function call.
            true ->
              compile_regular_bc_call(name, live_args, sig, env, dst, fs, vm)
          end
        end
    end
  catch
    {:vm_err, err} -> err
  end

  defp ret_dst_target?(:ret), do: true
  defp ret_dst_target?({:ret_off, _}), do: true
  defp ret_dst_target?(_), do: false

  defp compile_self_tail_call(args, entry_lbl, mask, tparams, env, fs, vm) do
    live_args = filter_live(args, mask)
    paired = Enum.zip(live_args, tparams)
    saved = fs.cur

    changed =
      paired
      |> Enum.with_index()
      |> Enum.filter(fn {{arg, {pn, _pty, poff, _raw_w, _buf_slot, active?}}, _idx} ->
        active? and not same_param_var?(arg, pn, poff, env)
      end)

    # Identify varying `arena_ty?` params eligible to mutate their own `buf_slot`
    # in place. Allow at most ONE in-place update per tail call (picking the
    # largest struct), so Step 1 stages all other changed parameters into fresh
    # temporaries while every `buf_slot` still holds its pre-iteration value.
    in_place_candidates =
      Enum.filter(changed, fn {{arg, {pn, _pty, poff, _raw_w, buf_slot, _act}}, _idx} ->
        buf_slot != nil and in_place_mutator_call?(arg, pn, poff, env, vm)
      end)

    chosen_idx =
      case in_place_candidates do
        [] ->
          nil

        cands ->
          {_item, idx} =
            Enum.max_by(cands, fn {{_arg, {_pn, _pty, _poff, raw_w, _, _}}, _i} -> raw_w end)

          idx
      end

    {in_place_items, temp_items} =
      Enum.split_with(changed, fn {_item, idx} -> idx == chosen_idx end)

    # Step 1: evaluate all non-in-place changed args into fresh temps while all `buf_slot`s
    # still hold the previous iteration's values.
    res_temps =
      Enum.reduce_while(temp_items, {:ok, [], fs, vm}, fn {{arg,
                                                            {_pn, pty, poff, raw_w, buf_slot, _}},
                                                           _idx},
                                                          {:ok, copies, f_a, v_a} ->
        if buf_slot != nil do
          {t_buf, f_a} = alloc_slot(f_a, raw_w)

          case compile_to(arg, env, pty, {:raw, t_buf}, nil, f_a, v_a) do
            {:ok, _, f_b, v_b} ->
              {:cont, {:ok, copies ++ [{buf_slot, t_buf, raw_w}], f_b, v_b}}

            {:error, _} = err ->
              {:halt, err}
          end
        else
          {t_slot, f_a} = alloc_slot(f_a, raw_w)

          case compile_to(arg, env, pty, {:slot, t_slot}, nil, f_a, v_a) do
            {:ok, _, f_b, v_b} ->
              {:cont, {:ok, copies ++ [{poff, t_slot, raw_w}], f_b, v_b}}

            {:error, _} = err ->
              {:halt, err}
          end
        end
      end)

    with {:ok, copies, fs, vm} <- res_temps do
      # Step 2: execute at most one in-place mutator call directly on its `buf_slot`.
      res_inplace =
        Enum.reduce_while(in_place_items, {:ok, fs, vm}, fn {{arg,
                                                              {_pn, pty, _poff, _raw_w, buf_slot,
                                                               _}}, _idx},
                                                            {:ok, f_a, v_a} ->
          case compile_to(arg, env, pty, {:raw, buf_slot}, nil, f_a, v_a) do
            {:ok, _, f_b, v_b} -> {:cont, {:ok, f_b, v_b}}
            {:error, _} = err -> {:halt, err}
          end
        end)

      with {:ok, fs, vm} <- res_inplace do
        # Step 3: copy temp buffers/slots into parameter slots, then jump to entry_lbl.
        fs =
          Enum.reduce(copies, fs, fn {dst_s, src_s, w}, f_acc ->
            emit_copy_insns(dst_s, src_s, w, f_acc)
          end)

        fs = emit_i(fs, {:jmp, entry_lbl})
        {:ok, :tail, restore_slot(fs, saved), vm}
      end
    end
  end

  # True when `arg` is a call to a verified mutator (native leaf or non-self-rec
  # bytecode fn) `f(..., pn, ...)` whose mutated parameter IS unshadowed `pn`
  # with exact root provenance `{:root, poff, {0, _}}`, and every other
  # `arena_ty?` argument has provenance provably disjoint from `poff` (failing
  # closed on `:unknown` or any overlap).
  defp in_place_mutator_call?(arg, pn, poff, env, vm) do
    case unwrap_ann(arg) do
      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{head_tag, cname}, cargs} when head_tag in [:var, :def] ->
            case lookup_mut_meta(cname, vm) do
              %{mut_param: mut_idx, live_mask: mask, params: params} when is_integer(mut_idx) ->
                clive = filter_live(cargs, mask)

                length(clive) == length(params) and
                  same_param_var?(Enum.at(clive, mut_idx), pn, poff, env) and
                  match?({:root, ^poff, {0, _}}, get_prov(env, pn)) and
                  clive
                  |> Enum.zip(params)
                  |> Enum.with_index()
                  |> Enum.all?(fn {{ca, {_cpn, cpty}}, ci} ->
                    ci == mut_idx or not Structured.arena_ty?(cpty) or
                      prov_disjoint_from_slot?(expr_prov(ca, env, vm), poff)
                  end)

              _ ->
                false
            end

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp compile_ptr_index_call(
         {:ptr, max_i, stride, ret_ty},
         [arg0, arg1],
         [{_, p0_ty}, {_, p1_ty}],
         env,
         dst,
         fs,
         vm
       ) do
    ret_w = Structured.type_words(ret_ty)

    case dst do
      {:slot, d} ->
        if env_var_term?(arg0, env) do
          saved = fs.cur

          with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
               {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
            fs = fs |> emit_i({:idx_ptr, d, p, idx, max_i, stride}) |> restore_slot(saved)
            {:ok, ret_ty, fs, vm}
          end
        else
          {buf, fs} = alloc_slot(fs, ret_w)
          saved = fs.cur

          with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
               {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
            {tmp_p, fs} = alloc_slot(fs, 1)

            fs =
              fs
              |> emit_i({:idx_ptr, tmp_p, p, idx, max_i, stride})
              |> emit_load_ptr_insns(buf, tmp_p, 0, ret_w)
              |> emit_i({:addr, d, buf})
              |> restore_slot(saved)

            {:ok, ret_ty, fs, vm}
          end
        end

      {:raw, d} ->
        saved = fs.cur

        with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
             {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
          {tmp_p, fs} = alloc_slot(fs, 1)

          fs =
            fs
            |> emit_i({:idx_ptr, tmp_p, p, idx, max_i, stride})
            |> emit_load_ptr_insns(d, tmp_p, 0, ret_w)
            |> restore_slot(saved)

          {:ok, ret_ty, fs, vm}
        end

      :ret ->
        saved = fs.cur

        with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
             {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
          {tmp_p, fs} = alloc_slot(fs, 1)

          fs =
            fs
            |> emit_i({:idx_ptr, tmp_p, p, idx, max_i, stride})
            |> emit_i({:ret_ptr, tmp_p, ret_w})
            |> restore_slot(saved)

          {:ok, ret_ty, fs, vm}
        end

      {:ret_off, roff} ->
        saved = fs.cur

        with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
             {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
          {tmp_p, fs} = alloc_slot(fs, 1)

          fs =
            fs
            |> emit_i({:idx_ptr, tmp_p, p, idx, max_i, stride})
            |> emit_i({:store_roff, roff, tmp_p, ret_w, 1})
            |> restore_slot(saved)

          {:ok, ret_ty, fs, vm}
        end
    end
  end

  defp compile_ptr_index_call(
         {:load, max_i, stride, ret_ty},
         [arg0, arg1],
         [{_, p0_ty}, {_, p1_ty}],
         env,
         dst,
         fs,
         vm
       ) do
    ret_w = Structured.type_words(ret_ty)
    saved = fs.cur

    with {:ok, p, _, fs, vm} <- compile_to_slot(arg0, env, p0_ty, fs, vm),
         {:ok, idx, _, fs, vm} <- compile_to_slot(arg1, env, p1_ty, fs, vm) do
      {tmp_p, fs} = alloc_slot(fs, 1)
      fs = emit_i(fs, {:idx_ptr, tmp_p, p, idx, max_i, stride})

      fs =
        case dst do
          {tag, d} when tag in [:slot, :raw] ->
            emit_load_ptr_insns(fs, d, tmp_p, 0, ret_w)

          :ret ->
            emit_i(fs, {:ret_ptr, tmp_p, ret_w})

          {:ret_off, roff} ->
            emit_i(fs, {:store_roff, roff, tmp_p, ret_w, 1})
        end

      {:ok, ret_ty, restore_slot(fs, saved), vm}
    end
  end

  defp compile_leaf_call(leaf, live_args, sig, env, dst, fs, vm) do
    ret_arena? = Structured.arena_ty?(sig.ret_ty)
    ret_w = Structured.type_words(sig.ret_ty)

    {box_dst, raw_dst, fs} =
      case dst do
        {:slot, d} when ret_arena? ->
          {buf, fs1} = alloc_slot(fs, ret_w)
          {d, {:raw, buf}, fs1}

        {:slot, d} ->
          {nil, {:raw, d}, fs}

        {:raw, d} ->
          {nil, {:raw, d}, fs}

        {:ret_off, off} ->
          {nil, {:ret_off, off}, fs}

        :ret ->
          {nil, :ret, fs}
      end

    saved = fs.cur

    {stage_dst, call_dst, fs} =
      if ret_dst_target?(raw_dst) and fs.mut_slot != nil and
           not ret_dst_call_safe?(
             leaf.name,
             live_args,
             sig.params,
             raw_dst,
             ret_w,
             fs.mut_slot,
             env,
             vm
           ) do
        {tmp, fs1} = alloc_slot(fs, ret_w)
        {{raw_dst, tmp}, {:raw, tmp}, fs1}
      else
        {nil, raw_dst, fs}
      end

    total_arg_w = Enum.reduce(sig.params, 0, fn {_, ty}, a -> a + slot_words(ty) end)

    {arg_base, fs, vm} =
      case {live_args, sig.params} do
        {[single_arg], [{_, single_ty}]} ->
          case compile_to_slot(single_arg, env, single_ty, fs, vm) do
            {:ok, s, _, f2, v2} -> {s, f2, v2}
            {:error, _} = err -> throw({:vm_err, err})
          end

        _ ->
          {base, f1} = alloc_slot(fs, total_arg_w)

          {f2, v2} =
            Enum.zip([live_args, sig.params, leaf.param_slot_offsets])
            |> Enum.reduce({f1, vm}, fn {arg, {_, pty}, off}, {f_a, v_a} ->
              case compile_to(arg, env, pty, {:slot, base + off}, nil, f_a, v_a) do
                {:ok, _, f_b, v_b} -> {f_b, v_b}
                {:error, _} = err -> throw({:vm_err, err})
              end
            end)

          {base, f2, v2}
      end

    fs =
      case call_dst do
        {:raw, rd} ->
          f1 = emit_i(fs, {:leaf, rd, leaf.id, arg_base})
          if box_dst != nil, do: emit_i(f1, {:addr, box_dst, rd}), else: f1

        {:ret_off, off} ->
          emit_i(fs, {:leaf_roff, off, leaf.id, arg_base})

        :ret ->
          emit_i(fs, {:leaf_ret, leaf.id, arg_base})
      end

    fs =
      case stage_dst do
        nil -> fs
        {:ret, tmp} -> emit_i(fs, {:ret, tmp, ret_w})
        {{:ret_off, off}, tmp} -> emit_i(fs, {:store_roff, off, tmp, ret_w, 0})
      end

    {:ok, sig.ret_ty, restore_slot(fs, saved), vm}
  end

  defp inlineable_bc_fn?(name, sig, vm) do
    vm.inline_depth < @max_inline_depth and
      not MapSet.member?(vm.compiling, name) and
      length(sig.params) <= 3 and
      (MapSet.member?(sig.all_param_names, name) or not mentions_var?(name, sig.body)) and
      not has_mnat?(sig.body) and
      ast_size(sig.body) <= @max_inline_ast_nodes
  end

  defp compile_inlined_bc_call(name, live_args, sig, env, dst, fs, vm) do
    ret_arena? = Structured.arena_ty?(sig.ret_ty)
    ret_w = Structured.type_words(sig.ret_ty)

    {box_dst, raw_dst, fs} =
      case dst do
        {:slot, d} when ret_arena? ->
          {buf, fs1} = alloc_slot(fs, ret_w)
          {d, {:raw, buf}, fs1}

        {:slot, d} ->
          {nil, {:slot, d}, fs}

        {:raw, d} ->
          {nil, {:raw, d}, fs}

        {:ret_off, off} ->
          {nil, {:ret_off, off}, fs}

        :ret ->
          {nil, :ret, fs}
      end

    saved = fs.cur
    active_indices = MapSet.new(Map.values(sig.active_params))

    eval_res =
      live_args
      |> Enum.zip(sig.params)
      |> Enum.with_index()
      |> Enum.reduce_while({:ok, %{}, fs, vm}, fn {{arg, {_pn, pty}}, idx},
                                                  {:ok, slot_map, f_a, v_a} ->
        if MapSet.member?(active_indices, idx) do
          aprov = expr_prov(arg, env, v_a)

          case compile_to_slot(arg, env, pty, f_a, v_a) do
            {:ok, s, _, f_b, v_b} ->
              {:cont, {:ok, Map.put(slot_map, idx, {s, pty, aprov}), f_b, v_b}}

            {:error, _} = err ->
              {:halt, err}
          end
        else
          {:cont, {:ok, slot_map, f_a, v_a}}
        end
      end)

    with {:ok, slot_map, fs, vm} <- eval_res do
      callee_env =
        Enum.reduce(sig.active_params, %{}, fn {pname, idx}, acc ->
          {s, pty, aprov} = Map.fetch!(slot_map, idx)
          put_env(acc, pname, {:slot, s, pty}, aprov)
        end)

      vm_in = %{
        vm
        | compiling: MapSet.put(vm.compiling, name),
          inline_depth: vm.inline_depth + 1
      }

      with {:ok, rty, fs, vm_out} <-
             compile_to(sig.body, callee_env, sig.ret_ty, raw_dst, nil, fs, vm_in) do
        fs =
          case {box_dst, raw_dst} do
            {d, {:raw, rd}} when d != nil -> emit_i(fs, {:addr, d, rd})
            _ -> fs
          end

        vm_final = %{
          vm_out
          | compiling: MapSet.delete(vm_out.compiling, name),
            inline_depth: vm.inline_depth
        }

        {:ok, rty, restore_slot(fs, saved), vm_final}
      end
    end
  end

  defp compile_regular_bc_call(name, live_args, sig, env, dst, fs, vm) do
    ret_arena? = Structured.arena_ty?(sig.ret_ty)
    ret_w = Structured.type_words(sig.ret_ty)

    {box_dst, raw_dst, fs} =
      case dst do
        {:slot, d} when ret_arena? ->
          {buf, fs1} = alloc_slot(fs, ret_w)
          {d, {:raw, buf}, fs1}

        {:slot, d} ->
          {nil, {:raw, d}, fs}

        {:raw, d} ->
          {nil, {:raw, d}, fs}

        {:ret_off, off} ->
          {nil, {:ret_off, off}, fs}

        :ret ->
          {nil, :ret, fs}
      end

    saved = fs.cur

    {stage_dst, call_dst, fs} =
      if ret_dst_target?(raw_dst) and fs.mut_slot != nil and
           not ret_dst_call_safe?(
             name,
             live_args,
             sig.params,
             raw_dst,
             ret_w,
             fs.mut_slot,
             env,
             vm
           ) do
        {tmp, fs1} = alloc_slot(fs, ret_w)
        {{raw_dst, tmp}, {:raw, tmp}, fs1}
      else
        {nil, raw_dst, fs}
      end

    eval_res =
      Enum.zip(live_args, sig.params)
      |> Enum.reduce_while({:ok, [], fs, vm}, fn {arg, {_, pty}}, {:ok, slots, f_a, v_a} ->
        case compile_to_slot(arg, env, pty, f_a, v_a) do
          {:ok, s, _, f_b, v_b} ->
            {:cont, {:ok, slots ++ [{s, slot_words(pty)}], f_b, v_b}}

          {:error, _} = err ->
            {:halt, err}
        end
      end)

    with {:ok, arg_slots, fs, vm} <- eval_res,
         {:ok, callee_meta, vm} <- ensure_bc_fn(name, sig, vm) do
      fs =
        Enum.zip(arg_slots, callee_meta.param_offsets)
        |> Enum.reduce(fs, fn {{src, sw}, poff}, f_a ->
          emit_i(f_a, {:arg_copy, poff, src, sw})
        end)

      fs = %{fs | callees: MapSet.put(fs.callees, name)}

      fs =
        case call_dst do
          {:raw, rd} ->
            f1 = emit_i(fs, {:call, rd, name})
            if box_dst != nil, do: emit_i(f1, {:addr, box_dst, rd}), else: f1

          {:ret_off, off} ->
            emit_i(fs, {:call_roff, off, name})

          :ret ->
            fs
            |> emit_i({:call_ret, name})
            |> emit_i(:ret_void)
        end

      fs =
        case stage_dst do
          nil -> fs
          {:ret, tmp} -> emit_i(fs, {:ret, tmp, ret_w})
          {{:ret_off, off}, tmp} -> emit_i(fs, {:store_roff, off, tmp, ret_w, 0})
        end

      {:ok, sig.ret_ty, restore_slot(fs, saved), vm}
    end
  end

  defp same_param_var?(arg, pn, poff, env) do
    case unwrap_ann(arg) do
      {:var, ^pn} ->
        case Map.get(env, pn) do
          {:slot, ^poff, _} -> true
          _ -> false
        end

      _ ->
        false
    end
  end

  # Recognizes closed terms whose flattened u32 representation is all zeros.
  defp all_zero_const?(term, env, ctx, depth \\ 0)
  defp all_zero_const?(_term, _env, _ctx, depth) when depth > 4, do: false
  defp all_zero_const?({:ann, e, _}, env, ctx, depth), do: all_zero_const?(e, env, ctx, depth)
  defp all_zero_const?(:ze, _env, _ctx, _depth), do: true
  defp all_zero_const?(:one, _env, _ctx, _depth), do: true
  defp all_zero_const?({:nat, 0}, _env, _ctx, _depth), do: true
  defp all_zero_const?({:word, false, []}, _env, _ctx, _depth), do: true
  defp all_zero_const?({:word, {:lit, _, 0}, []}, _env, _ctx, _depth), do: true
  defp all_zero_const?({:word, :none, []}, _env, _ctx, _depth), do: true
  defp all_zero_const?({:f32, {:flit, 0}, []}, _env, _ctx, _depth), do: true

  defp all_zero_const?({:word, {:of, _}, [n]}, _env, _ctx, _depth),
    do: match?({:ok, 0}, nat_closed(n))

  defp all_zero_const?({:toi64, n}, _env, _ctx, _depth),
    do: match?({:ok, 0}, nat_closed(n))

  defp all_zero_const?({:pair, a, b}, env, ctx, depth),
    do: all_zero_const?(a, env, ctx, depth) and all_zero_const?(b, env, ctx, depth)

  defp all_zero_const?({:var, name}, env, ctx, depth) do
    cond do
      Map.has_key?(env, name) ->
        false

      Map.has_key?(ctx.ctors, name) ->
        %{index: idx, ctor: ctor} = Map.fetch!(ctx.ctors, name)
        idx == 0 and not Enum.any?(ctor_live_mask(ctor))

      Map.has_key?(ctx.runs, name) ->
        case fn_sig(name, ctx) do
          {:ok, %{params: [], body: body}} -> all_zero_const?(body, %{}, ctx, depth + 1)
          _ -> false
        end

      true ->
        false
    end
  end

  defp all_zero_const?({:def, name}, _env, ctx, depth) do
    case fn_sig(name, ctx) do
      {:ok, %{params: [], body: body}} -> all_zero_const?(body, %{}, ctx, depth + 1)
      _ -> false
    end
  end

  defp all_zero_const?({:app, _, _} = app, env, ctx, depth) do
    case collect_apps(app, []) do
      {{:var, cname}, args} when is_map_key(ctx.ctors, cname) ->
        %{data: dname, index: idx, ctor: ctor} = Map.fetch!(ctx.ctors, cname)

        case Structured.resolve_ty({:var, dname}, ctx) do
          {:ok, {:enum, _, _}} ->
            idx == 0

          {:ok, {:struct, _, _, _}} ->
            live_args = filter_live(args, ctor_live_mask(ctor))
            Enum.all?(live_args, &all_zero_const?(&1, env, ctx, depth + 1))

          _ ->
            false
        end

      {{head_tag, rname}, args} when head_tag in [:var, :def] and is_map_key(ctx.runs, rname) ->
        case fn_sig(rname, ctx) do
          {:ok, %{params: [], body: body, live_mask: lm}} ->
            filter_live(args, lm) == [] and all_zero_const?(body, %{}, ctx, depth + 1)

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp all_zero_const?(_, _env, _ctx, _depth), do: false

  defp ast_size({:ann, e, _}), do: ast_size(e)
  defp ast_size({:var, _}), do: 1
  defp ast_size({:def, _}), do: 1
  defp ast_size({:nat, _}), do: 1
  defp ast_size(:ze), do: 1
  defp ast_size(:one), do: 1
  defp ast_size({:su, e}), do: 1 + ast_size(e)
  defp ast_size({:toi64, e}), do: 1 + ast_size(e)
  defp ast_size({:word, _, args}), do: 1 + Enum.reduce(args, 0, &(ast_size(&1) + &2))
  defp ast_size({:f32, _, args}), do: 1 + Enum.reduce(args, 0, &(ast_size(&1) + &2))
  defp ast_size({:pair, a, b}), do: 1 + ast_size(a) + ast_size(b)
  defp ast_size({:app, f, a}), do: 1 + ast_size(f) + ast_size(a)
  defp ast_size({:lam, _, _, _, body}), do: 1 + ast_size(body)
  defp ast_size({:letp, s, _, _, body}), do: 1 + ast_size(s) + ast_size(body)
  defp ast_size({:munit, s, _, _, u}), do: 1 + ast_size(s) + ast_size(u)

  defp ast_size({:mwbool, s, _, _, bs}),
    do: 2 + ast_size(s) + Enum.reduce(bs, 0, fn {_, _, b}, acc -> acc + ast_size(b) end)

  defp ast_size({:mopt, s, _, _, bs}),
    do: 2 + ast_size(s) + Enum.reduce(bs, 0, fn {_, _, b}, acc -> acc + ast_size(b) end)

  defp ast_size({:mdata, s, _, _, bs}),
    do: 1 + ast_size(s) + Enum.reduce(bs, 0, fn {_, _, b}, acc -> acc + ast_size(b) end)

  defp ast_size({:mnat, s, _, _, z, _, sb}), do: 4 + ast_size(s) + ast_size(z) + ast_size(sb)
  defp ast_size(_), do: 1

  defp has_mnat?({:mnat, _, _, _, _, _, _}), do: true
  defp has_mnat?({:ann, e, _}), do: has_mnat?(e)
  defp has_mnat?(t) when is_tuple(t), do: Enum.any?(Tuple.to_list(t), &has_mnat?/1)
  defp has_mnat?(l) when is_list(l), do: Enum.any?(l, &has_mnat?/1)
  defp has_mnat?(_), do: false

  # ---------------------------------------------------------------------
  # Primitive op emission helpers
  # ---------------------------------------------------------------------

  defp emit_unop_to_dst(sub, src, _out_w, {tag, dst}, fs) when tag in [:slot, :raw] do
    emit_i(fs, {:unop, dst, sub, src})
  end

  defp emit_unop_to_dst(sub, src, out_w, :ret, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:unop, tmp, sub, src}) |> emit_i({:ret, tmp, out_w})
    restore_slot(fs, saved)
  end

  defp emit_unop_to_dst(sub, src, out_w, {:ret_off, off}, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:unop, tmp, sub, src}) |> emit_i({:store_roff, off, tmp, out_w, 0})
    restore_slot(fs, saved)
  end

  defp emit_binop32_to_dst(sub, s1, s2, _out_w, {tag, dst}, fs) when tag in [:slot, :raw] do
    emit_i(fs, {:binop32, dst, sub, s1, s2})
  end

  defp emit_binop32_to_dst(sub, s1, s2, out_w, :ret, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:binop32, tmp, sub, s1, s2}) |> emit_i({:ret, tmp, out_w})
    restore_slot(fs, saved)
  end

  defp emit_binop32_to_dst(sub, s1, s2, out_w, {:ret_off, off}, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:binop32, tmp, sub, s1, s2}) |> emit_i({:store_roff, off, tmp, out_w, 0})
    restore_slot(fs, saved)
  end

  defp emit_binop64_to_dst(sub, s1, s2, _out_w, {tag, dst}, fs) when tag in [:slot, :raw] do
    emit_i(fs, {:binop64, dst, sub, s1, s2})
  end

  defp emit_binop64_to_dst(sub, s1, s2, out_w, :ret, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:binop64, tmp, sub, s1, s2}) |> emit_i({:ret, tmp, out_w})
    restore_slot(fs, saved)
  end

  defp emit_binop64_to_dst(sub, s1, s2, out_w, {:ret_off, off}, fs) do
    saved = fs.cur
    {tmp, fs} = alloc_slot(fs, out_w)
    fs = fs |> emit_i({:binop64, tmp, sub, s1, s2}) |> emit_i({:store_roff, off, tmp, out_w, 0})
    restore_slot(fs, saved)
  end

  defp emit_word_bin(op, :u32, s1, s2, dst, fs, vm) do
    sub =
      case op do
        :add -> @b32_u32_add
        :sub -> @b32_u32_sub
        :mul -> @b32_u32_mul
        :and -> @b32_u32_and
        :or -> @b32_u32_or
        :xor -> @b32_u32_xor
      end

    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), vm}
  end

  defp emit_word_bin(op, :u8, s1, s2, dst, fs, vm) do
    sub =
      case op do
        :add -> @b32_u8_add
        :sub -> @b32_u8_sub
        :mul -> @b32_u8_mul
        :and -> @b32_u8_and
        :or -> @b32_u8_or
        :xor -> @b32_u8_xor
      end

    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), %{vm | used_u8_ops: true}}
  end

  defp emit_word_bin(op, k, s1, s2, dst, fs, vm) when k in [:u64, :i64] do
    sub =
      case op do
        :add -> @b64_add
        :sub -> @b64_sub
        :mul -> @b64_mul
        :and -> @b64_and
        :or -> @b64_or
        :xor -> @b64_xor
      end

    vm = %{vm | used_u64: true, used_u64_ops: MapSet.put(vm.used_u64_ops, op)}
    {emit_binop64_to_dst(sub, s1, s2, 2, dst, fs), vm}
  end

  defp emit_word_cmp(op, :u32, s1, s2, dst, fs, vm) do
    sub =
      case op do
        :eq -> @b32_u32_eq
        :lt -> @b32_u32_lt
        :le -> @b32_u32_le
      end

    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), vm}
  end

  defp emit_word_cmp(op, :u8, s1, s2, dst, fs, vm) do
    sub =
      case op do
        :eq -> @b32_u8_eq
        :lt -> @b32_u8_lt
        :le -> @b32_u8_le
      end

    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), %{vm | used_u8_ops: true}}
  end

  defp emit_word_cmp(op, k, s1, s2, dst, fs, vm) when k in [:u64, :i64] do
    {sub, u64_op} =
      case {op, k} do
        {:eq, _} -> {@b64_eq, :eq}
        {:lt, :u64} -> {@b64_lt, :lt}
        {:le, :u64} -> {@b64_le, :le}
        {:lt, :i64} -> {@b64_ilt, :ilt}
        {:le, :i64} -> {@b64_ile, :ile}
      end

    vm = %{vm | used_u64: true, used_u64_ops: MapSet.put(vm.used_u64_ops, u64_op)}
    {emit_binop64_to_dst(sub, s1, s2, 1, dst, fs), vm}
  end

  defp emit_word_divrem(op, :u32, s1, s2, dst, fs, vm) do
    sub = if op == :div, do: @b32_u32_div, else: @b32_u32_rem
    {emit_binop32_to_dst(sub, s1, s2, 2, dst, fs), vm}
  end

  defp emit_word_divrem(op, :u8, s1, s2, dst, fs, vm) do
    sub = if op == :div, do: @b32_u8_div, else: @b32_u8_rem
    {emit_binop32_to_dst(sub, s1, s2, 2, dst, fs), %{vm | used_u8_ops: true}}
  end

  defp emit_word_divrem(op, k, s1, s2, dst, fs, vm) when k in [:u64, :i64] do
    {sub, u64_op} =
      case {op, k} do
        {:div, :u64} -> {@b64_div, :div}
        {:rem, :u64} -> {@b64_rem, :rem}
        {:div, :i64} -> {@b64_idiv, :idiv}
        {:rem, :i64} -> {@b64_irem, :irem}
      end

    vm = %{
      vm
      | used_u64: true,
        used_opt_u64: true,
        used_u64_ops: MapSet.put(vm.used_u64_ops, u64_op)
    }

    {emit_binop64_to_dst(sub, s1, s2, 3, dst, fs), vm}
  end

  defp emit_word_shift(op, :u32, s1, s2, dst, fs, vm) do
    sub = if op == :shl, do: @b32_u32_shl, else: @b32_u32_shr
    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), vm}
  end

  defp emit_word_shift(op, :u8, s1, s2, dst, fs, vm) do
    sub = if op == :shl, do: @b32_u8_shl, else: @b32_u8_shr
    {emit_binop32_to_dst(sub, s1, s2, 1, dst, fs), %{vm | used_u8_ops: true}}
  end

  defp emit_word_shift(op, k, s1, s2, dst, fs, vm) when k in [:u64, :i64] do
    {sub, u64_op} =
      case {op, k} do
        {:shl, _} -> {@b64_shl, :shl}
        {:shr, :u64} -> {@b64_shr, :shr}
        {:shr, :i64} -> {@b64_ishr, :ishr}
      end

    vm = %{vm | used_u64: true, used_u64_ops: MapSet.put(vm.used_u64_ops, u64_op)}
    {emit_binop64_to_dst(sub, s1, s2, 2, dst, fs), vm}
  end

  # ---------------------------------------------------------------------
  # Static type inference for allocating temporary slots
  # ---------------------------------------------------------------------

  defp infer_ty({:ann, e, _}, env, exp, vm), do: infer_ty(e, env, exp, vm)

  defp infer_ty({:var, name}, env, _exp, vm) do
    cond do
      Map.has_key?(env, name) ->
        case Map.fetch!(env, name) do
          {:slot, _s, ty} -> {:ok, ty}
          {:index_slot, _s, ty} -> {:ok, ty}
          {:ptr_field_ref, _p, _off, ty} -> {:ok, ty}
          {:ptr_field_val, _p, _off, ty} -> {:ok, ty}
        end

      Map.has_key?(vm.ctx.ctors, name) ->
        %{data: dname} = Map.fetch!(vm.ctx.ctors, name)
        Structured.resolve_ty({:var, dname}, vm.ctx)

      Map.has_key?(vm.ctx.runs, name) ->
        with {:ok, sig} <- fn_sig(name, vm.ctx), do: {:ok, sig.ret_ty}

      true ->
        {:error, "unbound variable #{name} in WGSL VM"}
    end
  end

  defp infer_ty({:def, name}, _env, _exp, vm) do
    with {:ok, sig} <- fn_sig(name, vm.ctx), do: {:ok, sig.ret_ty}
  end

  defp infer_ty(:ze, _, _, _), do: {:ok, :nat}
  defp infer_ty(:one, _, _, _), do: {:ok, :unit}
  defp infer_ty({:nat, _}, _, _, _), do: {:ok, :nat}
  defp infer_ty({:su, _}, _, _, _), do: {:ok, :nat}
  defp infer_ty({:word, true, []}, _, _, _), do: {:ok, :wbool}
  defp infer_ty({:word, false, []}, _, _, _), do: {:ok, :wbool}
  defp infer_ty({:word, {:lit, k, _}, []}, _, _, _), do: {:ok, k}
  defp infer_ty({:word, {:of, k}, _}, _, _, _), do: {:ok, k}
  defp infer_ty({:toi64, _}, _, _, _), do: {:ok, :i64}
  defp infer_ty({:word, :none, []}, _, {:opt, _} = exp, _), do: {:ok, exp}

  defp infer_ty({:word, :some, [x]}, env, exp, vm) do
    inner_exp =
      case exp do
        {:opt, k} -> k
        _ -> nil
      end

    with {:ok, k} <- infer_ty(x, env, inner_exp, vm), do: {:ok, {:opt, k}}
  end

  defp infer_ty({:word, {:cast, dst}, _}, _, _, _), do: {:ok, dst}
  defp infer_ty({:word, :not, [x]}, env, exp, vm), do: infer_ty(x, env, exp, vm)

  defp infer_ty({:word, op, [x, _]}, env, exp, vm)
       when op in [:add, :sub, :mul, :and, :or, :xor, :shl, :shr],
       do: infer_ty(x, env, exp, vm)

  defp infer_ty({:word, op, _}, _, _, _) when op in [:eq, :lt, :le], do: {:ok, :wbool}

  defp infer_ty({:word, op, [x, _]}, env, _exp, vm) when op in [:div, :rem] do
    with {:ok, k} <- infer_ty(x, env, nil, vm), do: {:ok, {:opt, k}}
  end

  defp infer_ty({:f32, {:flit, _}, []}, _, _, _), do: {:ok, :f32}
  defp infer_ty({:f32, op, _}, _, _, _) when op in [:flt, :fle], do: {:ok, :wbool}
  defp infer_ty({:f32, _, _}, _, _, _), do: {:ok, :f32}

  defp infer_ty({:pair, a, b}, env, exp, vm) do
    {ea, eb} =
      case exp do
        {:pair, ta, tb} -> {ta, tb}
        _ -> {nil, nil}
      end

    with {:ok, ta} <- infer_ty(a, env, ea, vm),
         {:ok, tb} <- infer_ty(b, env, eb, vm) do
      {:ok, {:pair, ta, tb}}
    end
  end

  defp infer_ty({:letp, scrut, a, b, body}, env, exp, vm) do
    if exp do
      {:ok, exp}
    else
      with {:ok, {:pair, ta, tb}} <- infer_ty(scrut, env, nil, vm) do
        env2 = env |> maybe_bind_slot(a, 0, ta) |> maybe_bind_slot(b, 0, tb)
        infer_ty(body, env2, nil, vm)
      end
    end
  end

  defp infer_ty({:mwbool, _, _, _, branches}, env, exp, vm) do
    if exp do
      {:ok, exp}
    else
      case Enum.find(branches, fn {c, _, _} -> c == "wtrue" end) do
        {_, [], tbody} -> infer_ty(tbody, env, nil, vm)
        _ -> {:error, "missing wtrue"}
      end
    end
  end

  defp infer_ty({:mopt, _, _, _, branches}, env, exp, vm) do
    if exp do
      {:ok, exp}
    else
      case Enum.find(branches, fn {c, _, _} -> c == "wnone" end) do
        {_, [], nbody} -> infer_ty(nbody, env, nil, vm)
        _ -> {:error, "missing wnone"}
      end
    end
  end

  defp infer_ty({:mnat, _, _, _, zbody, _, _}, env, exp, vm) do
    if exp, do: {:ok, exp}, else: infer_ty(zbody, env, nil, vm)
  end

  defp infer_ty({:munit, _, _, _, ubody}, env, exp, vm) do
    if exp, do: {:ok, exp}, else: infer_ty(ubody, env, nil, vm)
  end

  defp infer_ty({:mdata, scrut, _, _, branches}, env, exp, vm) do
    if exp do
      {:ok, exp}
    else
      with {:ok, sty} <- infer_ty(scrut, env, nil, vm) do
        case sty do
          {:struct, _, cname, fields} ->
            {_, binders, body} = Enum.find(branches, fn {c, _, _} -> c == cname end)
            %{ctor: ctor} = Map.fetch!(vm.ctx.ctors, cname)

            with {:ok, _live, active, all_names} <-
                   extract_pattern_binders(binders, ctor_live_mask(ctor), fields) do
              env2 =
                env
                |> delete_shadowed_names(all_names)
                |> then(fn e ->
                  Enum.reduce(active, e, fn {bn, li}, acc ->
                    {_fn, fty} = Enum.at(fields, li)
                    Map.put(acc, bn, {:slot, 0, fty})
                  end)
                end)

              infer_ty(body, env2, nil, vm)
            end

          {:enum, _, [first | _]} ->
            {_, [], body} = Enum.find(branches, fn {c, _, _} -> c == first end)
            infer_ty(body, env, nil, vm)
        end
      end
    end
  end

  defp infer_ty({:app, _, _} = app, env, exp, vm) do
    case collect_apps(app, []) do
      {{:lam, _, _, _, _} = lam, args} ->
        if exp do
          {:ok, exp}
        else
          with {:ok, binds, body} <- peel_lams(lam, args, []) do
            env2 =
              Enum.reduce(binds, env, fn {qty, ty_ast, bname, _}, acc ->
                cond do
                  bname == "_" ->
                    acc

                  erased_qty?(qty) ->
                    Map.delete(acc, bname)

                  true ->
                    {:ok, bty} = Structured.resolve_ty(ty_ast, vm.ctx)
                    Map.put(acc, bname, {:slot, 0, bty})
                end
              end)

            infer_ty(body, env2, nil, vm)
          end
        end

      {{head_tag, name}, args} when head_tag in [:var, :def] ->
        cond do
          name == "fin32" ->
            {:ok, :u32}

          name == "fst" ->
            with {:ok, {:pair, ta, _}} <- infer_ty(hd(args), env, nil, vm), do: {:ok, ta}

          name == "snd" ->
            with {:ok, {:pair, _, tb}} <- infer_ty(hd(args), env, nil, vm), do: {:ok, tb}

          Map.has_key?(vm.ctx.nat_prims, name) ->
            {:ok, :nat}

          Map.has_key?(vm.ctx.ctors, name) ->
            %{data: dname} = Map.fetch!(vm.ctx.ctors, name)
            Structured.resolve_ty({:var, dname}, vm.ctx)

          Map.has_key?(vm.ctx.runs, name) ->
            with {:ok, sig} <- fn_sig(name, vm.ctx), do: {:ok, sig.ret_ty}

          true ->
            {:error, "cannot infer type of #{name}"}
        end

      _ ->
        {:error, "cannot infer type of application in WGSL VM"}
    end
  end

  defp infer_ty(_other, _env, exp, _vm) when not is_nil(exp), do: {:ok, exp}
  defp infer_ty(other, _env, _exp, _vm), do: {:error, "cannot infer type of #{inspect(other)}"}

  # ---------------------------------------------------------------------
  # Bytecode assembler & static peak arena / call-depth verifier
  # ---------------------------------------------------------------------

  defp assemble_program(root_meta, out_words, vm) do
    all_metas = [root_meta | Enum.map(vm.fn_order, &Map.fetch!(vm.fns, &1))]

    # 1. Static peak arena and max call depth over the acyclic call graph.
    {peak_map, depth_map} =
      Enum.reduce(vm.fn_order, {%{}, %{}}, fn fname, {pm, dm} ->
        m = Map.fetch!(vm.fns, fname)
        compute_fn_bounds(m, pm, dm)
      end)

    {peak_map, depth_map} = compute_fn_bounds(root_meta, peak_map, depth_map)
    root_peak = Map.fetch!(peak_map, "__root__")
    max_depth = max(1, Map.fetch!(depth_map, "__root__"))
    vm_state_words = 5 + 3 * max_depth
    raw_arena = vm_state_words + out_words + root_peak
    arena_words = div(raw_arena + 15, 16) * 16

    # 2. Expand `:arg_copy` pseudo-instructions using finalized `frame_words`.
    expanded =
      Enum.map(all_metas, fn m ->
        fw = m.frame_words

        insns =
          Enum.map(m.insns, fn
            {:arg_copy, poff, src, 1} -> {:mov, fw + poff, src}
            {:arg_copy, poff, src, 2} -> {:mov2, fw + poff, src}
            {:arg_copy, poff, src, 4} -> {:mov4, fw + poff, src}
            {:arg_copy, poff, src, w} -> {:copy, fw + poff, src, w}
            {:call, ret_slot, callee} -> {:call_fn, ret_slot, fw, callee}
            {:call_roff, off, callee} -> {:call_roff_fn, off, fw, callee}
            {:call_ret, callee} -> {:call_ret_fn, fw, callee}
            other -> other
          end)

        %{m | insns: insns}
      end)

    with :ok <- check_all_slots(expanded) do
      # 3. Pass 1: assign PC offsets to every function and local label, and collect switch tables.
      {fn_pcs, lbl_pcs, switch_tables, pc_after_code} =
        Enum.reduce(expanded, {%{}, %{}, [], 0}, fn m, {fmap, lmap, tabs, pc} ->
          fmap = Map.put(fmap, m.name, pc)

          {lmap2, tabs2, pc2} =
            Enum.reduce(m.insns, {lmap, tabs, pc}, fn insn, {lm, tb, p} ->
              case insn do
                {:label, lbl} ->
                  {Map.put(lm, {m.name, lbl}, p), tb, p}

                {:switch, _s, _cnt, lbls} ->
                  tab_id = length(tb)
                  {lm, tb ++ [{tab_id, m.name, lbls}], p + 2}

                _ ->
                  {lm, tb, p + insn_word_len(insn)}
              end
            end)

          {fmap, lmap2, tabs2, pc2}
        end)

      {tab_pcs, table_words} =
        Enum.reduce(switch_tables, {%{}, []}, fn {tab_id, fname, lbls}, {tmap, tws} ->
          start = pc_after_code + length(tws)
          targets = Enum.map(lbls, fn l -> Map.fetch!(lbl_pcs, {fname, l}) end)
          {Map.put(tmap, tab_id, start), tws ++ targets}
        end)

      # 4. Pass 2: verify 26-bit jump target bounds and encode every instruction to `u32` words.
      with :ok <- check_jmp_targets(expanded, lbl_pcs) do
        {code_words, _tab_cursor} =
          Enum.reduce(expanded, {[], 0}, fn m, {wacc, tid} ->
            Enum.reduce(m.insns, {wacc, tid}, fn insn, {wa, ti} ->
              case insn do
                {:label, _} ->
                  {wa, ti}

                {:switch, s, cnt, _lbls} ->
                  tpc = Map.fetch!(tab_pcs, ti)
                  {wa ++ [pack(@op_switch, s, cnt), tpc], ti + 1}

                other ->
                  {wa ++ encode_insn(other, m.name, fn_pcs, lbl_pcs), ti}
              end
            end)
          end)

        {:ok, code_words ++ table_words, max_depth, vm_state_words, arena_words}
      end
    end
  end

  defp check_jmp_targets(expanded, lbl_pcs) do
    Enum.reduce_while(expanded, :ok, fn m, :ok ->
      case Enum.find_value(m.insns, fn
             {:jmp, lbl} ->
               t = Map.fetch!(lbl_pcs, {m.name, lbl})

               if t > @max_jmp_target,
                 do: {:error, "WGSL VM jmp target #{t} exceeds #{@max_jmp_target}"},
                 else: nil

             _ ->
               nil
           end) do
        nil -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp compute_fn_bounds(m, peak_map, depth_map) do
    callee_peak =
      Enum.reduce(m.callees, 0, fn c, acc ->
        max(acc, Map.fetch!(peak_map, c))
      end)

    callee_depth =
      Enum.reduce(m.callees, 0, fn c, acc ->
        max(acc, 1 + Map.fetch!(depth_map, c))
      end)

    {Map.put(peak_map, m.name, m.frame_words + callee_peak),
     Map.put(depth_map, m.name, callee_depth)}
  end

  defp check_all_slots(expanded) do
    Enum.reduce_while(expanded, :ok, fn m, :ok ->
      case Enum.find_value(m.insns, &check_insn_slots/1) do
        nil -> {:cont, :ok}
        err -> {:halt, err}
      end
    end)
  end

  defp check_slot(v, _label) when is_integer(v) and v >= 0 and v <= @max_slot_enc, do: nil
  defp check_slot(v, label), do: {:error, "WGSL VM #{label} #{v} exceeds #{@max_slot_enc}"}

  defp check_insn_slots({op, a, b})
       when op in [:mov, :mov2, :mov4, :zero, :const_s, :ret, :addr, :ret_ptr],
       do: check_slot(a, "slot a") || check_slot(b, "slot b")

  defp check_insn_slots({:copy, a, b, _w}),
    do: check_slot(a, "copy dst") || check_slot(b, "copy src")

  defp check_insn_slots({:add_imm, a, b, _imm}),
    do: check_slot(a, "add_imm dst") || check_slot(b, "add_imm ptr")

  defp check_insn_slots({op, a, b, _off}) when op in [:load_ptr1, :load_ptr4],
    do: check_slot(a, "load_ptr dst") || check_slot(b, "load_ptr ptr")

  defp check_insn_slots({:load_ptr, a, b, off, w}) do
    check_slot(a, "load_ptr dst") ||
      check_slot(b, "load_ptr ptr") ||
      if(off <= 65_535 and w <= 65_535,
        do: nil,
        else: {:error, "WGSL VM load_ptr range overflow"}
      )
  end

  defp check_insn_slots({:idx_ptr, a, b, idx_s, max_i, _stride}) do
    check_slot(a, "idx_ptr dst") ||
      check_slot(b, "idx_ptr ptr") ||
      if(idx_s <= 65_535 and max_i <= 65_535,
        do: nil,
        else: {:error, "WGSL VM idx_ptr range overflow"}
      )
  end

  defp check_insn_slots({:const32, a, _}), do: check_slot(a, "const32 dst")
  defp check_insn_slots({:const64, a, _, _}), do: check_slot(a, "const64 dst")

  defp check_insn_slots({:unop, a, _sub, src}),
    do: check_slot(a, "unop dst") || check_slot(src, "unop src")

  defp check_insn_slots({op, a, _sub, s1, s2}) when op in [:binop32, :binop64] do
    check_slot(a, "binop dst") ||
      if(s1 <= 65_535 and s2 <= 65_535, do: nil, else: {:error, "WGSL VM binop src overflow"})
  end

  defp check_insn_slots({:call_fn, ret_slot, fw, _}),
    do: check_slot(ret_slot, "call ret_slot") || check_slot(fw, "call frame_words")

  defp check_insn_slots({:call_roff_fn, off, fw, _}),
    do: check_slot(off, "call_roff off") || check_slot(fw, "call_roff frame_words")

  defp check_insn_slots({:call_ret_fn, fw, _}), do: check_slot(fw, "call_ret frame_words")
  defp check_insn_slots({:leaf, d, _id, _ab}), do: check_slot(d, "leaf dst")
  defp check_insn_slots({:leaf_roff, off, _id, _ab}), do: check_slot(off, "leaf_roff off")

  defp check_insn_slots({:store_roff, off, src, w, _is_ptr}) do
    check_slot(off, "store_roff off") ||
      check_slot(src, "store_roff src") ||
      if(w <= 65_535, do: nil, else: {:error, "WGSL VM store_roff width overflow"})
  end

  defp check_insn_slots({:jz, s, _}), do: check_slot(s, "jz slot")
  defp check_insn_slots({:jnz, s, _}), do: check_slot(s, "jnz slot")

  defp check_insn_slots({:switch, s, cnt, _}),
    do: check_slot(s, "switch slot") || check_slot(cnt, "switch count")

  defp check_insn_slots(_), do: nil

  defp insn_word_len({:mov, _, _}), do: 1
  defp insn_word_len({:mov2, _, _}), do: 1
  defp insn_word_len({:mov4, _, _}), do: 1
  defp insn_word_len({:copy, _, _, _}), do: 2
  defp insn_word_len({:zero, _, _}), do: 1
  defp insn_word_len({:const_s, _, _}), do: 1
  defp insn_word_len({:const32, _, _}), do: 2
  defp insn_word_len({:const64, _, _, _}), do: 3
  defp insn_word_len({:unop, _, _, _}), do: 2
  defp insn_word_len({:binop32, _, _, _, _}), do: 2
  defp insn_word_len({:binop64, _, _, _, _}), do: 2
  defp insn_word_len({:jmp, _}), do: 1
  defp insn_word_len({:jz, _, _}), do: 2
  defp insn_word_len({:jnz, _, _}), do: 2
  defp insn_word_len({:call_fn, _, _, _}), do: 2
  defp insn_word_len({:call_roff_fn, _, _, _}), do: 2
  defp insn_word_len({:call_ret_fn, _, _}), do: 2
  defp insn_word_len({:ret, _, _}), do: 1
  defp insn_word_len(:ret_void), do: 1
  defp insn_word_len({:leaf, _, _, _}), do: 2
  defp insn_word_len({:leaf_roff, _, _, _}), do: 2
  defp insn_word_len({:leaf_ret, _, _}), do: 2
  defp insn_word_len({:addr, _, _}), do: 1
  defp insn_word_len({:add_imm, _, _, _}), do: 2
  defp insn_word_len({:load_ptr, _, _, _, _}), do: 2
  defp insn_word_len({:load_ptr1, _, _, _}), do: 2
  defp insn_word_len({:load_ptr4, _, _, _}), do: 2
  defp insn_word_len({:ret_ptr, _, _}), do: 1
  defp insn_word_len({:idx_ptr, _, _, _, _, _}), do: 3
  defp insn_word_len({:store_roff, _, _, _, _}), do: 2

  defp pack(op, a, b), do: bor(bor(band(op, 63), bsl(band(a, 8_191), 6)), bsl(band(b, 8_191), 19))

  defp encode_insn({:mov, a, b}, _, _, _), do: [pack(@op_mov, a, b)]
  defp encode_insn({:mov2, a, b}, _, _, _), do: [pack(@op_mov2, a, b)]
  defp encode_insn({:mov4, a, b}, _, _, _), do: [pack(@op_mov4, a, b)]
  defp encode_insn({:copy, a, b, w}, _, _, _), do: [pack(@op_copy, a, b), w]
  defp encode_insn({:zero, a, w}, _, _, _), do: [pack(@op_zero, a, w)]
  defp encode_insn({:const_s, a, v}, _, _, _), do: [pack(@op_const_s, a, v)]
  defp encode_insn({:const32, a, v}, _, _, _), do: [pack(@op_const32, a, 0), v]
  defp encode_insn({:const64, a, lo, hi}, _, _, _), do: [pack(@op_const64, a, 0), lo, hi]
  defp encode_insn({:unop, a, sub, src}, _, _, _), do: [pack(@op_unop, a, sub), src]

  defp encode_insn({:binop32, a, sub, s1, s2}, _, _, _),
    do: [pack(@op_binop32, a, sub), bor(band(s1, 65_535), bsl(band(s2, 65_535), 16))]

  defp encode_insn({:binop64, a, sub, s1, s2}, _, _, _),
    do: [pack(@op_binop64, a, sub), bor(band(s1, 65_535), bsl(band(s2, 65_535), 16))]

  defp encode_insn({:jmp, lbl}, fname, _fmap, lmap) do
    t = Map.fetch!(lmap, {fname, lbl})
    [bor(@op_jmp, bsl(t, 6))]
  end

  defp encode_insn({:jz, s, lbl}, fname, _fmap, lmap),
    do: [pack(@op_jz, s, 0), Map.fetch!(lmap, {fname, lbl})]

  defp encode_insn({:jnz, s, lbl}, fname, _fmap, lmap),
    do: [pack(@op_jnz, s, 0), Map.fetch!(lmap, {fname, lbl})]

  defp encode_insn({:call_fn, ret_slot, fw, callee}, _fname, fmap, _lmap),
    do: [pack(@op_call, ret_slot, fw), Map.fetch!(fmap, callee)]

  defp encode_insn({:call_roff_fn, off, fw, callee}, _fname, fmap, _lmap),
    do: [pack(@op_call_roff, off, fw), Map.fetch!(fmap, callee)]

  defp encode_insn({:call_ret_fn, fw, callee}, _fname, fmap, _lmap),
    do: [pack(@op_call_ret, 0, fw), Map.fetch!(fmap, callee)]

  defp encode_insn({:ret, src, w}, _, _, _), do: [pack(@op_ret, src, w)]
  defp encode_insn(:ret_void, _, _, _), do: [pack(@op_ret_void, 0, 0)]
  defp encode_insn({:leaf, d, id, ab}, _, _, _), do: [pack(@op_leaf, d, id), ab]
  defp encode_insn({:leaf_roff, off, id, ab}, _, _, _), do: [pack(@op_leaf_roff, off, id), ab]
  defp encode_insn({:leaf_ret, id, ab}, _, _, _), do: [pack(@op_leaf_ret, 0, id), ab]
  defp encode_insn({:addr, d, buf}, _, _, _), do: [pack(@op_addr, d, buf)]
  defp encode_insn({:add_imm, d, p, imm}, _, _, _), do: [pack(@op_add_imm, d, p), imm]

  defp encode_insn({:load_ptr, d, p, off, w}, _, _, _),
    do: [pack(@op_load_ptr, d, p), bor(band(off, 65_535), bsl(band(w, 65_535), 16))]

  defp encode_insn({:load_ptr1, d, p, off}, _, _, _), do: [pack(@op_load_ptr1, d, p), off]
  defp encode_insn({:load_ptr4, d, p, off}, _, _, _), do: [pack(@op_load_ptr4, d, p), off]
  defp encode_insn({:ret_ptr, p, w}, _, _, _), do: [pack(@op_ret_ptr, p, w)]

  defp encode_insn({:idx_ptr, d, p, idx_s, max_i, stride}, _, _, _),
    do: [pack(@op_idx_ptr, d, p), bor(band(idx_s, 65_535), bsl(band(max_i, 65_535), 16)), stride]

  defp encode_insn({:store_roff, off, src, w, is_ptr}, _, _, _),
    do: [pack(@op_store_roff, off, src), bor(band(w, 65_535), bsl(band(is_ptr, 1), 16))]

  # ---------------------------------------------------------------------
  # WGSL Rendering
  # ---------------------------------------------------------------------

  defp render_wgsl(
         name,
         ret_ty,
         out_words,
         root_init_wgsl,
         fields,
         unique_inputs,
         buf_map,
         bc_words,
         max_depth,
         vm_state_words,
         arena_words,
         vm
       ) do
    leaf_dispatch_fn = render_leaf_dispatch(vm)

    {leaf_arena_helpers_src, leaf_fns_src, leaf_structs_src, merged_runtime_st, needs_a_copy?} =
      render_leaf_closure(vm, leaf_dispatch_fn)

    out_at = 1 + length(unique_inputs)
    arena_at = out_at + 1
    bc_at = out_at + 2
    status_at = out_at + 3

    input_decls =
      unique_inputs
      |> Enum.with_index(1)
      |> Enum.map_join("\n", fn {{iname, _ity}, bind_idx} ->
        "@group(0) @binding(#{bind_idx}) var<storage, read> #{Map.fetch!(buf_map, iname)}: array<u32>;"
      end)

    params_rows = Enum.map_join(fields, "\n", fn {f, _} -> "    #{f}: u32," end)

    bc_bytes = for w <- bc_words, into: <<>>, do: <<w::little-unsigned-32>>
    bc_sha = :crypto.hash(:sha256, bc_bytes) |> Base.encode16(case: :lower)
    binop64_case = render_binop64_case(vm)
    vm_loop = render_vm_loop(vm, binop64_case)

    out_copy_lines =
      cond do
        ret_ty == :u8 ->
          ["out[muro_ix] = (muro_arena[muro_base] & 255u);"]

        ret_ty == :wbool ->
          ["out[muro_ix] = select(0u, 1u, muro_arena[muro_base] != 0u);"]

        out_words == 1 ->
          ["out[muro_ix] = muro_arena[muro_base];"]

        true ->
          [
            "for (var muro_k: u32 = 0u; muro_k < #{out_words}u; muro_k = muro_k + 1u) {",
            "    out[muro_ix * #{out_words}u + muro_k] = muro_arena[muro_base + muro_k];",
            "}"
          ]
      end

    a_copy_alias =
      if needs_a_copy? do
        """
        fn muro_a_copy(dst: u32, src: u32, words: u32) {
            muro_vm_copy(dst, src, words);
        }
        """
        |> String.trim()
      else
        ""
      end

    init_indented = Enum.map_join(root_init_wgsl, "\n", &"        #{&1}")
    out_indented = Enum.map_join(out_copy_lines, "\n", &"        #{&1}")

    sections =
      [
        @trust,
        "// #{name}: structured bytecode kernel. Workgroup #{@wg}. Guard: muro_ix >= n.",
        "// muro_vm_bc: #{length(bc_words)} words (sha256 #{bc_sha})",
        Structured.runtime_helpers_for(merged_runtime_st),
        leaf_structs_src,
        """
        const MURO_ARENA_WORDS: u32 = #{arena_words}u;
        const MURO_VM_STATE_WORDS: u32 = #{vm_state_words}u;
        const MURO_MAX_CALL_DEPTH: u32 = #{max_depth}u;
        @group(0) @binding(#{arena_at}) var<storage, read_write> muro_arena: array<u32>;
        @group(0) @binding(#{bc_at}) var<storage, read> muro_bc: array<u32>;
        @group(0) @binding(#{status_at}) var<storage, read_write> muro_vm_status: array<atomic<u32>>;
        var<private> muro_cs_pc: array<u32, #{max_depth}>;
        var<private> muro_cs_fp: array<u32, #{max_depth}>;
        var<private> muro_cs_ret: array<u32, #{max_depth}>;

        fn muro_vm_copy(dst: u32, src: u32, cnt: u32) {
            if (dst != src) {
                let rev = (dst > src && dst < src + cnt);
                for (var k: u32 = 0u; k < cnt; k = k + 1u) {
                    let idx = select(k, cnt - 1u - k, rev);
                    muro_arena[dst + idx] = muro_arena[src + idx];
                }
            }
        }

        fn muro_bc_word(idx: u32) -> u32 {
            return muro_bc[idx];
        }
        """
        |> String.trim(),
        a_copy_alias,
        leaf_arena_helpers_src,
        leaf_fns_src,
        leaf_dispatch_fn,
        Structured.groups_fn_src(),
        "struct Params {\n#{params_rows}\n};",
        "@group(0) @binding(0) var<uniform> params: Params;",
        input_decls,
        "@group(0) @binding(#{out_at}) var<storage, read_write> out: array<u32>;",
        """
        @compute @workgroup_size(#{@wg})
        fn main(
            @builtin(workgroup_id) group: vec3<u32>,
            @builtin(local_invocation_id) lid: vec3<u32>,
        ) {
            let muro_g = group.y * #{@max_groups}u + group.x;
            if (muro_g >= muro_groups(params.n)) { return; }
            let muro_ix = muro_g * #{@wg}u + lid.x;
            if (muro_ix >= params.n) { return; }
            if (muro_ix >= arrayLength(&muro_arena) / MURO_ARENA_WORDS) { return; }
            let muro_st = muro_ix * MURO_ARENA_WORDS;
            let muro_base = muro_st + MURO_VM_STATE_WORDS;
            let muro_fp0 = muro_base + #{out_words}u;
            let muro_resume = atomicLoad(&muro_vm_status[0]);
            let muro_budget = atomicLoad(&muro_vm_status[2]);
            var pc: u32 = 0u;
            var fp: u32 = muro_fp0;
            var ret_dst: u32 = muro_base;
            var csp: u32 = 0u;
            if (muro_resume == 0u) {
                muro_arena[muro_st] = 0u;
        #{init_indented}
            } else {
                if (muro_arena[muro_st] == 2u) { return; }
                pc = muro_arena[muro_st + 1u];
                fp = muro_arena[muro_st + 2u];
                ret_dst = muro_arena[muro_st + 3u];
                csp = muro_arena[muro_st + 4u];
                for (var ci: u32 = 0u; ci < csp; ci = ci + 1u) {
                    muro_cs_pc[ci] = muro_arena[muro_st + 5u + ci];
                    muro_cs_fp[ci] = muro_arena[muro_st + 5u + MURO_MAX_CALL_DEPTH + ci];
                    muro_cs_ret[ci] = muro_arena[muro_st + 5u + 2u * MURO_MAX_CALL_DEPTH + ci];
                }
            }
        #{vm_loop}
            if (done) {
                muro_arena[muro_st] = 2u;
        #{out_indented}
            } else {
                muro_arena[muro_st] = 1u;
                muro_arena[muro_st + 1u] = pc;
                muro_arena[muro_st + 2u] = fp;
                muro_arena[muro_st + 3u] = ret_dst;
                muro_arena[muro_st + 4u] = csp;
                for (var ci: u32 = 0u; ci < csp; ci = ci + 1u) {
                    muro_arena[muro_st + 5u + ci] = muro_cs_pc[ci];
                    muro_arena[muro_st + 5u + MURO_MAX_CALL_DEPTH + ci] = muro_cs_fp[ci];
                    muro_arena[muro_st + 5u + 2u * MURO_MAX_CALL_DEPTH + ci] = muro_cs_ret[ci];
                }
                atomicStore(&muro_vm_status[1], 1u);
            }
        }
        """
        |> String.trim()
      ]
      |> Enum.reject(&(&1 == ""))

    Enum.join(sections, "\n\n") <> "\n"
  end

  defp render_leaf_closure(vm, leaf_dispatch_fn) do
    direct_st = vm.direct_st
    metas = Map.values(direct_st.fns)
    by_wgsl = Map.new(metas, &{&1.wgsl_name, &1})

    callees_map =
      Map.new(metas, fn m ->
        rest =
          case String.split(m.src, "\n", parts: 2) do
            [_, r] -> r
            _ -> ""
          end

        cs =
          Regex.scan(~r/\b(muro_f_[A-Za-z0-9_]+)\s*\(/, rest)
          |> Enum.map(fn [_, c] -> c end)
          |> Enum.filter(&Map.has_key?(by_wgsl, &1))

        {m.wgsl_name, cs}
      end)

    needed_wgsl =
      Enum.reduce(vm.leaves, MapSet.new(), fn leaf, acc ->
        MapSet.union(acc, transitive_callees(leaf.wgsl_name, callees_map))
      end)

    ordered_leaf_metas =
      direct_st.fn_order
      |> Enum.map(&Map.fetch!(direct_st.fns, &1))
      |> Enum.filter(&MapSet.member?(needed_wgsl, &1.wgsl_name))

    leaf_fns_src = Enum.map_join(ordered_leaf_metas, "\n\n", & &1.src)
    needs_a_copy? = String.contains?(leaf_fns_src, "muro_a_copy(")

    leaf_arena_helpers_src = collect_needed_arena_helpers(leaf_fns_src, direct_st)
    combined_leaf_src = Enum.join([leaf_arena_helpers_src, leaf_fns_src, leaf_dispatch_fn], "\n")

    needed_structs = collect_needed_structs(combined_leaf_src, direct_st)
    leaf_structs_src = render_needed_structs(needed_structs, direct_st)

    u64_ops = merge_leaf_u64_ops(vm.used_u64_ops, combined_leaf_src)
    u32_div = String.contains?(combined_leaf_src, "muro_u32_div(")
    u32_rem = String.contains?(combined_leaf_src, "muro_u32_rem(")
    u8_div = String.contains?(combined_leaf_src, "muro_u8_div(")
    u8_rem = String.contains?(combined_leaf_src, "muro_u8_rem(")

    opt_u32 =
      vm.used_opt_u32 or u32_div or u32_rem or u8_div or u8_rem or
        String.contains?(combined_leaf_src, "MuroOptU32") or
        String.contains?(leaf_structs_src, "MuroOptU32")

    opt_u64 =
      vm.used_opt_u64 or
        Enum.any?([:div, :rem, :idiv, :irem], &MapSet.member?(u64_ops, &1)) or
        String.contains?(combined_leaf_src, "MuroOptU64") or
        String.contains?(leaf_structs_src, "MuroOptU64")

    used_u64 =
      vm.used_u64 or opt_u64 or MapSet.size(u64_ops) > 0 or
        String.contains?(combined_leaf_src, "MuroU64") or
        String.contains?(leaf_structs_src, "MuroU64")

    merged = %{
      used_u64: used_u64,
      used_u64_ops: u64_ops,
      used_opt_u32: opt_u32,
      used_opt_u64: opt_u64,
      used_u32_div: u32_div,
      used_u32_rem: u32_rem,
      used_u8_div: u8_div,
      used_u8_rem: u8_rem,
      used_shl_8: String.contains?(combined_leaf_src, "muro_shl_8("),
      used_shr_8: String.contains?(combined_leaf_src, "muro_shr_8("),
      used_shl_32: String.contains?(combined_leaf_src, "muro_shl_32("),
      used_shr_32: String.contains?(combined_leaf_src, "muro_shr_32(")
    }

    {leaf_arena_helpers_src, leaf_fns_src, leaf_structs_src, merged, needs_a_copy?}
  end

  defp collect_needed_arena_helpers(src, direct_st) do
    load_by_name =
      for {_k, {fname, fsrc}} <- direct_st.arena_loads, into: %{} do
        {fname, fsrc}
      end

    store_by_name =
      for {_k, {fname, fsrc}} <- direct_st.arena_stores, into: %{} do
        {fname, fsrc}
      end

    all_by_name = Map.merge(load_by_name, store_by_name)

    seeds =
      Regex.scan(~r/\b(muro_a_(?:load|store)_[A-Za-z0-9_]+)\s*\(/, src)
      |> Enum.map(fn [_, n] -> n end)
      |> Enum.filter(&Map.has_key?(all_by_name, &1))
      |> MapSet.new()

    needed = expand_arena_helper_deps(MapSet.to_list(seeds), seeds, all_by_name)

    loads =
      for k <- direct_st.arena_load_order,
          {fname, fsrc} = Map.fetch!(direct_st.arena_loads, k),
          MapSet.member?(needed, fname) do
        fsrc
      end

    stores =
      for k <- direct_st.arena_store_order,
          {fname, fsrc} = Map.fetch!(direct_st.arena_stores, k),
          MapSet.member?(needed, fname) do
        fsrc
      end

    Enum.join(loads ++ stores, "\n\n")
  end

  defp expand_arena_helper_deps([], vis, _all), do: vis

  defp expand_arena_helper_deps([name | rest], vis, all) do
    fsrc = Map.fetch!(all, name)

    body =
      case String.split(fsrc, "\n", parts: 2) do
        [_, r] -> r
        _ -> ""
      end

    nexts =
      Regex.scan(~r/\b(muro_a_(?:load|store)_[A-Za-z0-9_]+)\s*\(/, body)
      |> Enum.map(fn [_, n] -> n end)
      |> Enum.filter(&(Map.has_key?(all, &1) and not MapSet.member?(vis, &1)))

    vis2 = Enum.reduce(nexts, vis, &MapSet.put(&2, &1))
    expand_arena_helper_deps(nexts ++ rest, vis2, all)
  end

  defp merge_leaf_u64_ops(ops, src) do
    checks = [
      {:add, "muro_u64_add("},
      {:sub, "muro_u64_sub("},
      {:mul, "muro_u64_mul("},
      {:and, "muro_u64_and("},
      {:or, "muro_u64_or("},
      {:xor, "muro_u64_xor("},
      {:not, "muro_u64_not("},
      {:eq, "muro_u64_eq("},
      {:lt, "muro_u64_lt("},
      {:le, "muro_u64_le("},
      {:ilt, "muro_i64_lt("},
      {:ile, "muro_i64_le("},
      {:shl, "muro_u64_shl("},
      {:shr, "muro_u64_shr("},
      {:ishr, "muro_i64_shr("},
      {:div, "muro_u64_div("},
      {:rem, "muro_u64_rem("},
      {:idiv, "muro_i64_div("},
      {:irem, "muro_i64_rem("}
    ]

    Enum.reduce(checks, ops, fn {k, pat}, acc ->
      if String.contains?(src, pat), do: MapSet.put(acc, k), else: acc
    end)
  end

  defp collect_needed_structs(src, direct_st) do
    all_struct_names =
      for {_name, {wname, _ty}} <- direct_st.structs, into: MapSet.new(), do: wname

    all_pair_names =
      for {_key, {pname, _ty}} <- direct_st.pairs, into: MapSet.new(), do: pname

    all_names = MapSet.union(all_struct_names, all_pair_names)

    seeds =
      Regex.scan(~r/\b(MuroD_[A-Za-z0-9_]+|MuroPair_[A-Za-z0-9_]+)\b/, src)
      |> Enum.map(fn [_, n] -> n end)
      |> Enum.filter(&MapSet.member?(all_names, &1))
      |> MapSet.new()

    expand_struct_deps(seeds, direct_st)
  end

  defp expand_struct_deps(set, direct_st) do
    defs_by_wname =
      Enum.reduce(direct_st.structs, %{}, fn {_n, {wn, {:struct, _, _, fields}}}, acc ->
        Map.put(acc, wn, Enum.map(fields, &elem(&1, 1)))
      end)
      |> then(fn m ->
        Enum.reduce(direct_st.pairs, m, fn {_k, {pn, {:pair, a, b}}}, acc ->
          Map.put(acc, pn, [a, b])
        end)
      end)

    do_expand_structs(MapSet.to_list(set), set, defs_by_wname, direct_st)
  end

  defp do_expand_structs([], vis, _defs, _st), do: vis

  defp do_expand_structs([wn | rest], vis, defs, st) do
    ftys = Map.get(defs, wn, [])

    child_wnames =
      Enum.flat_map(ftys, fn
        {:struct, name, _, [_ | _]} ->
          {cwn, _} = Map.fetch!(st.structs, name)
          [cwn]

        {:pair, a, b} ->
          {cpn, _} = Map.fetch!(st.pairs, Structured.pair_key_for(a, b))
          [cpn]

        _ ->
          []
      end)
      |> Enum.reject(&MapSet.member?(vis, &1))

    vis2 = Enum.reduce(child_wnames, vis, &MapSet.put(&2, &1))
    do_expand_structs(child_wnames ++ rest, vis2, defs, st)
  end

  defp render_needed_structs(needed, direct_st) do
    if MapSet.size(needed) == 0 do
      ""
    else
      data_structs =
        for name <- direct_st.struct_order,
            {wname, {:struct, ^name, _ctor, fields}} = Map.fetch!(direct_st.structs, name),
            fields != [],
            MapSet.member?(needed, wname) do
          rows =
            fields
            |> Enum.with_index()
            |> Enum.map_join("\n", fn {{_fname, fty}, i} ->
              "    f#{i}: #{Structured.store_wgsl_ty_for(fty, direct_st)},"
            end)

          "struct #{wname} {\n#{rows}\n};"
        end

      pair_structs =
        for key <- direct_st.pair_order,
            {pname, {:pair, a, b}} = Map.fetch!(direct_st.pairs, key),
            MapSet.member?(needed, pname) do
          "struct #{pname} {\n    fst: #{Structured.store_wgsl_ty_for(a, direct_st)},\n    snd: #{Structured.store_wgsl_ty_for(b, direct_st)},\n};"
        end

      Enum.join(data_structs ++ pair_structs, "\n\n")
    end
  end

  defp render_leaf_dispatch(%{leaves: []}), do: ""

  defp render_leaf_dispatch(%{leaves: leaves, direct_st: direct_st}) do
    # Pre-copy for all in-place mutator leaves shares a single `muro_vm_copy` call site
    # so NIR inlines the copy loop once rather than once per mutator case.
    mut_leaves = Enum.filter(leaves, &(&1.meta.mut_param != nil))

    pre_copy_block =
      if mut_leaves == [] do
        ""
      else
        pre_cases =
          Enum.map_join(mut_leaves, "\n", fn leaf ->
            mut_off = Enum.at(leaf.param_slot_offsets, leaf.meta.mut_param)

            "            case #{leaf.id}u: { cp_src = muro_arena[#{addr_expr("ap", mut_off)}]; cp_cnt = #{leaf.ret_words}u; }"
          end)

        """
            var cp_src: u32 = 0u;
            var cp_cnt: u32 = 0u;
            switch (id) {
        #{pre_cases}
                default: {}
            }
            if (cp_cnt > 0u) { muro_vm_copy(rp, cp_src, cp_cnt); }
        """
        |> String.trim_trailing()
      end

    cases =
      Enum.map_join(leaves, "\n", fn leaf ->
        mut_idx = leaf.meta.mut_param

        {arg_decls, arg_exprs} =
          Enum.zip([leaf.meta.params, leaf.param_slot_offsets])
          |> Enum.with_index()
          |> Enum.map(fn {{{_pn, pty}, off}, i} ->
            cond do
              mut_idx != nil and i == mut_idx ->
                {nil, "rp"}

              Structured.arena_ty?(pty) ->
                {"            let a#{i}: u32 = muro_arena[#{addr_expr("ap", off)}];", "a#{i}"}

              Structured.large_struct_ty?(pty) ->
                expr = load_val_from_arena("ap", off, pty, direct_st, false)

                {"            var a#{i}: #{Structured.wgsl_ty_for(pty, direct_st)} = #{expr};",
                 "&a#{i}"}

              true ->
                expr = load_val_from_arena("ap", off, pty, direct_st, false)
                {"            let a#{i} = #{expr};", "a#{i}"}
            end
          end)
          |> Enum.unzip()

        arg_decls = Enum.reject(arg_decls, &is_nil/1)
        call = "#{leaf.wgsl_name}(#{Enum.join(arg_exprs, ", ")})"

        tail_lines =
          cond do
            mut_idx != nil ->
              ["            #{call};"]

            Structured.arena_ty?(leaf.meta.ret_ty) ->
              [
                "            let r: u32 = #{call};",
                "            muro_vm_copy(rp, r, #{leaf.ret_words}u);"
              ]

            true ->
              store_lines = store_val_to_arena("rp", 0, "r", leaf.meta.ret_ty, false)
              ["            let r = #{call};"] ++ Enum.map(store_lines, &"            #{&1}")
          end

        body = Enum.join(arg_decls ++ tail_lines, "\n")
        "        case #{leaf.id}u: {\n#{body}\n        }"
      end)

    header =
      if pre_copy_block == "" do
        "fn muro_vm_leaf(id: u32, ap: u32, rp: u32) {"
      else
        "fn muro_vm_leaf(id: u32, ap: u32, rp: u32) {\n#{pre_copy_block}"
      end

    """
    #{header}
        switch (id) {
    #{cases}
            default: {}
        }
    }
    """
    |> String.trim()
  end

  defp load_val_from_arena(base, off, :u8, _st, _in_struct?),
    do: "(muro_arena[#{addr_expr(base, off)}] & 255u)"

  defp load_val_from_arena(base, off, :wbool, _st, false),
    do: "(muro_arena[#{addr_expr(base, off)}] != 0u)"

  defp load_val_from_arena(base, off, :wbool, _st, true),
    do: "select(0u, 1u, muro_arena[#{addr_expr(base, off)}] != 0u)"

  defp load_val_from_arena(base, off, :f32, _st, _in_struct?),
    do: "bitcast<f32>(muro_arena[#{addr_expr(base, off)}])"

  defp load_val_from_arena(base, off, k, _st, _in_struct?) when k in [:u64, :i64],
    do: "MuroU64(muro_arena[#{addr_expr(base, off)}], muro_arena[#{addr_expr(base, off + 1)}])"

  defp load_val_from_arena(base, off, {:opt, :u8}, _st, _in_struct?),
    do:
      "MuroOptU32(muro_arena[#{addr_expr(base, off)}], (muro_arena[#{addr_expr(base, off + 1)}] & 255u))"

  defp load_val_from_arena(base, off, {:opt, :u32}, _st, _in_struct?),
    do: "MuroOptU32(muro_arena[#{addr_expr(base, off)}], muro_arena[#{addr_expr(base, off + 1)}])"

  defp load_val_from_arena(base, off, {:opt, k}, _st, _in_struct?) when k in [:u64, :i64] do
    "MuroOptU64(muro_arena[#{addr_expr(base, off)}], MuroU64(muro_arena[#{addr_expr(base, off + 1)}], muro_arena[#{addr_expr(base, off + 2)}]))"
  end

  defp load_val_from_arena(base, off, {:struct, _, _, []}, _st, _in_struct?),
    do: "muro_arena[#{addr_expr(base, off)}]"

  defp load_val_from_arena(base, off, {:struct, name, _, fields}, st, _in_struct?) do
    {wname, _} = Map.fetch!(st.structs, name)

    {exprs, _} =
      Enum.map_reduce(fields, off, fn {_fn, fty}, o ->
        {load_val_from_arena(base, o, fty, st, true), o + Structured.type_words(fty)}
      end)

    "#{wname}(#{Enum.join(exprs, ", ")})"
  end

  defp load_val_from_arena(base, off, {:pair, a, b}, st, _in_struct?) do
    {pname, _} = Map.fetch!(st.pairs, Structured.pair_key_for(a, b))
    ea = load_val_from_arena(base, off, a, st, true)
    eb = load_val_from_arena(base, off + Structured.type_words(a), b, st, true)
    "#{pname}(#{ea}, #{eb})"
  end

  defp load_val_from_arena(base, off, _other, _st, _in_struct?),
    do: "muro_arena[#{addr_expr(base, off)}]"

  defp store_val_to_arena(base, off, ex, :u8, _in_struct?),
    do: ["muro_arena[#{addr_expr(base, off)}] = (#{ex} & 255u);"]

  defp store_val_to_arena(base, off, ex, :wbool, false),
    do: ["muro_arena[#{addr_expr(base, off)}] = select(0u, 1u, #{ex});"]

  defp store_val_to_arena(base, off, ex, :wbool, true),
    do: ["muro_arena[#{addr_expr(base, off)}] = select(0u, 1u, #{ex} != 0u);"]

  defp store_val_to_arena(base, off, ex, :f32, _in_struct?),
    do: ["muro_arena[#{addr_expr(base, off)}] = bitcast<u32>(#{ex});"]

  defp store_val_to_arena(base, off, ex, k, _in_struct?) when k in [:u64, :i64] do
    [
      "muro_arena[#{addr_expr(base, off)}] = (#{ex}).lo;",
      "muro_arena[#{addr_expr(base, off + 1)}] = (#{ex}).hi;"
    ]
  end

  defp store_val_to_arena(base, off, ex, {:opt, :u8}, _in_struct?) do
    [
      "muro_arena[#{addr_expr(base, off)}] = (#{ex}).tag;",
      "muro_arena[#{addr_expr(base, off + 1)}] = ((#{ex}).val & 255u);"
    ]
  end

  defp store_val_to_arena(base, off, ex, {:opt, :u32}, _in_struct?) do
    [
      "muro_arena[#{addr_expr(base, off)}] = (#{ex}).tag;",
      "muro_arena[#{addr_expr(base, off + 1)}] = (#{ex}).val;"
    ]
  end

  defp store_val_to_arena(base, off, ex, {:opt, k}, _in_struct?) when k in [:u64, :i64] do
    [
      "muro_arena[#{addr_expr(base, off)}] = (#{ex}).tag;",
      "muro_arena[#{addr_expr(base, off + 1)}] = (#{ex}).val.lo;",
      "muro_arena[#{addr_expr(base, off + 2)}] = (#{ex}).val.hi;"
    ]
  end

  defp store_val_to_arena(base, off, ex, {:struct, _, _, []}, _in_struct?),
    do: ["muro_arena[#{addr_expr(base, off)}] = #{ex};"]

  defp store_val_to_arena(base, off, ex, {:struct, _, _, fields}, _in_struct?) do
    {lines, _} =
      fields
      |> Enum.with_index()
      |> Enum.reduce({[], off}, fn {{_fn, fty}, i}, {acc, o} ->
        {acc ++ store_val_to_arena(base, o, "(#{ex}).f#{i}", fty, true),
         o + Structured.type_words(fty)}
      end)

    lines
  end

  defp store_val_to_arena(base, off, ex, {:pair, a, b}, _in_struct?) do
    store_val_to_arena(base, off, "(#{ex}).fst", a, true) ++
      store_val_to_arena(base, off + Structured.type_words(a), "(#{ex}).snd", b, true)
  end

  defp store_val_to_arena(base, off, ex, _other, _in_struct?),
    do: ["muro_arena[#{addr_expr(base, off)}] = #{ex};"]

  defp addr_expr(base, 0), do: base
  defp addr_expr(base, off), do: "(#{base} + #{off}u)"

  defp render_binop64_case(%{used_u64: false}), do: ""

  defp render_binop64_case(%{used_u64_ops: ops}) do
    arms =
      [
        {:add, @b64_add,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_add(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:sub, @b64_sub,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_sub(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:mul, @b64_mul,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_mul(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:and, @b64_and,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_and(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:or, @b64_or,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_or(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:xor, @b64_xor,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_xor(x, y); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:shl, @b64_shl,
         "let r = muro_u64_shl(x, y0); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:shr, @b64_shr,
         "let r = muro_u64_shr(x, y0); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:ishr, @b64_ishr,
         "let r = muro_i64_shr(x, y0); muro_arena[fp + a] = r.lo; muro_arena[fp + a + 1u] = r.hi;"},
        {:eq, @b64_eq,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); muro_arena[fp + a] = select(0u, 1u, muro_u64_eq(x, y));"},
        {:lt, @b64_lt,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); muro_arena[fp + a] = select(0u, 1u, muro_u64_lt(x, y));"},
        {:le, @b64_le,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); muro_arena[fp + a] = select(0u, 1u, muro_u64_le(x, y));"},
        {:ilt, @b64_ilt,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); muro_arena[fp + a] = select(0u, 1u, muro_i64_lt(x, y));"},
        {:ile, @b64_ile,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); muro_arena[fp + a] = select(0u, 1u, muro_i64_le(x, y));"},
        {:div, @b64_div,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_div(x, y); muro_arena[fp + a] = r.tag; muro_arena[fp + a + 1u] = r.val.lo; muro_arena[fp + a + 2u] = r.val.hi;"},
        {:rem, @b64_rem,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_u64_rem(x, y); muro_arena[fp + a] = r.tag; muro_arena[fp + a + 1u] = r.val.lo; muro_arena[fp + a + 2u] = r.val.hi;"},
        {:idiv, @b64_idiv,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_i64_div(x, y); muro_arena[fp + a] = r.tag; muro_arena[fp + a + 1u] = r.val.lo; muro_arena[fp + a + 2u] = r.val.hi;"},
        {:irem, @b64_irem,
         "let y = MuroU64(y0, muro_arena[fp + s2 + 1u]); let r = muro_i64_rem(x, y); muro_arena[fp + a] = r.tag; muro_arena[fp + a + 1u] = r.val.lo; muro_arena[fp + a + 2u] = r.val.hi;"}
      ]
      |> Enum.filter(fn {k, _, _} -> MapSet.member?(ops, k) end)
      |> Enum.map_join("\n", fn {_, code, body} ->
        "                    case #{code}u: { #{body} }"
      end)

    if arms == "" do
      ""
    else
      """
                  case #{@op_binop64}u: {
                      let w1 = muro_bc_word(pc);
                      pc = pc + 1u;
                      let s1 = w1 & 65535u;
                      let s2 = w1 >> 16u;
                      let x = MuroU64(muro_arena[fp + s1], muro_arena[fp + s1 + 1u]);
                      let y0 = muro_arena[fp + s2];
                      switch (b) {
      #{arms}
                          default: {}
                      }
                  }
      """
      |> String.trim_trailing()
    end
  end

  defp render_vm_loop(vm, binop64_case) do
    u8_cases =
      if vm.used_u8_ops do
        """
                        case #{@b32_u8_add}u: { muro_arena[fp + a] = (x + y) & 255u; }
                        case #{@b32_u8_sub}u: { muro_arena[fp + a] = (x - y) & 255u; }
                        case #{@b32_u8_mul}u: { muro_arena[fp + a] = (x * y) & 255u; }
                        case #{@b32_u8_and}u: { muro_arena[fp + a] = (x & y) & 255u; }
                        case #{@b32_u8_or}u: { muro_arena[fp + a] = (x | y) & 255u; }
                        case #{@b32_u8_xor}u: { muro_arena[fp + a] = (x ^ y) & 255u; }
                        case #{@b32_u8_shl}u: { muro_arena[fp + a] = select(0u, ((x & 255u) << (y & 7u)) & 255u, y < 8u); }
                        case #{@b32_u8_shr}u: { muro_arena[fp + a] = select(0u, (x & 255u) >> (y & 7u), y < 8u); }
                        case #{@b32_u8_eq}u: { muro_arena[fp + a] = select(0u, 1u, (x & 255u) == (y & 255u)); }
                        case #{@b32_u8_lt}u: { muro_arena[fp + a] = select(0u, 1u, (x & 255u) < (y & 255u)); }
                        case #{@b32_u8_le}u: { muro_arena[fp + a] = select(0u, 1u, (x & 255u) <= (y & 255u)); }
                        case #{@b32_u8_div}u: {
                            let bb = y & 255u;
                            if (bb == 0u) { muro_arena[fp + a] = 0u; muro_arena[fp + a + 1u] = 0u; }
                            else { muro_arena[fp + a] = 1u; muro_arena[fp + a + 1u] = (x & 255u) / bb; }
                        }
                        case #{@b32_u8_rem}u: {
                            let bb = y & 255u;
                            if (bb == 0u) { muro_arena[fp + a] = 0u; muro_arena[fp + a + 1u] = 0u; }
                            else { muro_arena[fp + a] = 1u; muro_arena[fp + a + 1u] = (x & 255u) % bb; }
                        }
        """
        |> String.trim_trailing()
      else
        ""
      end

    f32_bin_cases =
      if vm.used_f32 do
        """
                        case #{@b32_f32_add}u: { muro_arena[fp + a] = bitcast<u32>(bitcast<f32>(x) + bitcast<f32>(y)); }
                        case #{@b32_f32_sub}u: { muro_arena[fp + a] = bitcast<u32>(bitcast<f32>(x) - bitcast<f32>(y)); }
                        case #{@b32_f32_mul}u: { muro_arena[fp + a] = bitcast<u32>(bitcast<f32>(x) * bitcast<f32>(y)); }
                        case #{@b32_f32_div}u: { muro_arena[fp + a] = bitcast<u32>(bitcast<f32>(x) / bitcast<f32>(y)); }
                        case #{@b32_f32_min}u: { muro_arena[fp + a] = bitcast<u32>(min(bitcast<f32>(x), bitcast<f32>(y))); }
                        case #{@b32_f32_max}u: { muro_arena[fp + a] = bitcast<u32>(max(bitcast<f32>(x), bitcast<f32>(y))); }
                        case #{@b32_f32_flt}u: { muro_arena[fp + a] = select(0u, 1u, bitcast<f32>(x) < bitcast<f32>(y)); }
                        case #{@b32_f32_fle}u: { muro_arena[fp + a] = select(0u, 1u, bitcast<f32>(x) <= bitcast<f32>(y)); }
        """
        |> String.trim_trailing()
      else
        ""
      end

    f32_un_cases =
      if vm.used_f32 do
        """
                        case #{@un_f32_neg}u: { muro_arena[fp + a] = bitcast<u32>(-bitcast<f32>(x)); }
                        case #{@un_f32_rsqrt}u: { muro_arena[fp + a] = bitcast<u32>(inverseSqrt(bitcast<f32>(x))); }
        """
        |> String.trim_trailing()
      else
        ""
      end

    leaf_cases =
      if vm.leaves != [] do
        # Single `muro_vm_leaf` call site shared by OP_LEAF, OP_LEAF_RET, and OP_LEAF_ROFF
        # so NIR inlines the promoted leaf dispatch table once.
        """
                    case #{@op_leaf}u, #{@op_leaf_ret}u, #{@op_leaf_roff}u: {
                        let ab = muro_bc_word(pc);
                        pc = pc + 1u;
                        let is_ret = (op == #{@op_leaf_ret}u);
                        let ldst = select(select(fp + a, ret_dst, is_ret), ret_dst + a, op == #{@op_leaf_roff}u);
                        muro_vm_leaf(b, fp + ab, ldst);
                        if (is_ret) {
                            do_pop = true;
                        }
                    }
        """
        |> String.trim_trailing()
      else
        ""
      end

    extra_cases = Enum.reject([binop64_case, leaf_cases], &(&1 == "")) |> Enum.join("\n")

    """
        var done: bool = false;
        var vm_steps: u32 = 0u;
        loop {
            if (done) { break; }
            if (muro_budget > 0u && vm_steps >= muro_budget) { break; }
            vm_steps = vm_steps + 1u;
            let w0 = muro_bc_word(pc);
            pc = pc + 1u;
            let op = w0 & 63u;
            let a = (w0 >> 6u) & 8191u;
            let b = (w0 >> 19u) & 8191u;
            var do_pop: bool = false;
            var cp_dst: u32 = 0u;
            var cp_src: u32 = 0u;
            var cp_cnt: u32 = 0u;
            switch (op) {
                case #{@op_halt}u: {
                    done = true;
                }
                case #{@op_mov}u: {
                    muro_arena[fp + a] = muro_arena[fp + b];
                }
                case #{@op_mov2}u: {
                    let v0 = muro_arena[fp + b];
                    let v1 = muro_arena[fp + b + 1u];
                    muro_arena[fp + a] = v0;
                    muro_arena[fp + a + 1u] = v1;
                }
                case #{@op_mov4}u: {
                    let v0 = muro_arena[fp + b];
                    let v1 = muro_arena[fp + b + 1u];
                    let v2 = muro_arena[fp + b + 2u];
                    let v3 = muro_arena[fp + b + 3u];
                    muro_arena[fp + a] = v0;
                    muro_arena[fp + a + 1u] = v1;
                    muro_arena[fp + a + 2u] = v2;
                    muro_arena[fp + a + 3u] = v3;
                }
                case #{@op_copy}u: {
                    cp_cnt = muro_bc_word(pc);
                    pc = pc + 1u;
                    cp_dst = fp + a;
                    cp_src = fp + b;
                }
                case #{@op_zero}u: {
                    for (var k: u32 = 0u; k < b; k = k + 1u) {
                        muro_arena[fp + a + k] = 0u;
                    }
                }
                case #{@op_const_s}u: {
                    muro_arena[fp + a] = b;
                }
                case #{@op_const32}u: {
                    let imm = muro_bc_word(pc);
                    pc = pc + 1u;
                    muro_arena[fp + a] = imm;
                }
                case #{@op_const64}u: {
                    let lo = muro_bc_word(pc);
                    let hi = muro_bc_word(pc + 1u);
                    pc = pc + 2u;
                    muro_arena[fp + a] = lo;
                    muro_arena[fp + a + 1u] = hi;
                }
                case #{@op_addr}u: {
                    muro_arena[fp + a] = fp + b;
                }
                case #{@op_add_imm}u: {
                    let imm = muro_bc_word(pc);
                    pc = pc + 1u;
                    muro_arena[fp + a] = muro_arena[fp + b] + imm;
                }
                case #{@op_load_ptr}u: {
                    let w1 = muro_bc_word(pc);
                    pc = pc + 1u;
                    cp_dst = fp + a;
                    cp_src = muro_arena[fp + b] + (w1 & 65535u);
                    cp_cnt = w1 >> 16u;
                }
                case #{@op_load_ptr1}u: {
                    let off = muro_bc_word(pc);
                    pc = pc + 1u;
                    muro_arena[fp + a] = muro_arena[muro_arena[fp + b] + off];
                }
                case #{@op_load_ptr4}u: {
                    let off = muro_bc_word(pc);
                    pc = pc + 1u;
                    let src = muro_arena[fp + b] + off;
                    let v0 = muro_arena[src];
                    let v1 = muro_arena[src + 1u];
                    let v2 = muro_arena[src + 2u];
                    let v3 = muro_arena[src + 3u];
                    muro_arena[fp + a] = v0;
                    muro_arena[fp + a + 1u] = v1;
                    muro_arena[fp + a + 2u] = v2;
                    muro_arena[fp + a + 3u] = v3;
                }
                case #{@op_idx_ptr}u: {
                    let w1 = muro_bc_word(pc);
                    let stride = muro_bc_word(pc + 1u);
                    pc = pc + 2u;
                    let idx_s = w1 & 65535u;
                    let max_i = w1 >> 16u;
                    muro_arena[fp + a] = muro_arena[fp + b] + min(muro_arena[fp + idx_s], max_i) * stride;
                }
                case #{@op_unop}u: {
                    let src = muro_bc_word(pc);
                    pc = pc + 1u;
                    let x = muro_arena[fp + src];
                    switch (b) {
                        case #{@un_u8_mask}u: { muro_arena[fp + a] = x & 255u; }
                        case #{@un_u8_not}u: { muro_arena[fp + a] = (~x) & 255u; }
                        case #{@un_u32_not}u: { muro_arena[fp + a] = ~x; }
                        case #{@un_u32_suc}u: { muro_arena[fp + a] = x + 1u; }
                        case #{@un_u32_pred}u: { muro_arena[fp + a] = select(x - 1u, 0u, x == 0u); }
                        case #{@un_u32_to_u64}u: { muro_arena[fp + a] = x; muro_arena[fp + a + 1u] = 0u; }
                        case #{@un_u8_to_u64}u: { muro_arena[fp + a] = x & 255u; muro_arena[fp + a + 1u] = 0u; }
                        case #{@un_u64_not}u: { muro_arena[fp + a] = ~x; muro_arena[fp + a + 1u] = ~muro_arena[fp + src + 1u]; }
    #{f32_un_cases}
                        default: {}
                    }
                }
                case #{@op_binop32}u: {
                    let w1 = muro_bc_word(pc);
                    pc = pc + 1u;
                    let s1 = w1 & 65535u;
                    let s2 = w1 >> 16u;
                    let x = muro_arena[fp + s1];
                    let y = muro_arena[fp + s2];
                    switch (b) {
                        case #{@b32_u32_add}u: { muro_arena[fp + a] = x + y; }
                        case #{@b32_u32_sub}u: { muro_arena[fp + a] = x - y; }
                        case #{@b32_u32_mul}u: { muro_arena[fp + a] = x * y; }
                        case #{@b32_u32_and}u: { muro_arena[fp + a] = x & y; }
                        case #{@b32_u32_or}u: { muro_arena[fp + a] = x | y; }
                        case #{@b32_u32_xor}u: { muro_arena[fp + a] = x ^ y; }
                        case #{@b32_u32_shl}u: { muro_arena[fp + a] = select(0u, x << (y & 31u), y < 32u); }
                        case #{@b32_u32_shr}u: { muro_arena[fp + a] = select(0u, x >> (y & 31u), y < 32u); }
                        case #{@b32_u32_eq}u: { muro_arena[fp + a] = select(0u, 1u, x == y); }
                        case #{@b32_u32_lt}u: { muro_arena[fp + a] = select(0u, 1u, x < y); }
                        case #{@b32_u32_le}u: { muro_arena[fp + a] = select(0u, 1u, x <= y); }
                        case #{@b32_u32_div}u: {
                            if (y == 0u) { muro_arena[fp + a] = 0u; muro_arena[fp + a + 1u] = 0u; }
                            else { muro_arena[fp + a] = 1u; muro_arena[fp + a + 1u] = x / y; }
                        }
                        case #{@b32_u32_rem}u: {
                            if (y == 0u) { muro_arena[fp + a] = 0u; muro_arena[fp + a + 1u] = 0u; }
                            else { muro_arena[fp + a] = 1u; muro_arena[fp + a + 1u] = x % y; }
                        }
                        case #{@b32_nat_minus}u: { muro_arena[fp + a] = select(x - y, 0u, x <= y); }
    #{u8_cases}
    #{f32_bin_cases}
                        default: {}
                    }
                }
    #{extra_cases}
                case #{@op_jmp}u: {
                    pc = w0 >> 6u;
                }
                case #{@op_jz}u: {
                    let tgt = muro_bc_word(pc);
                    pc = pc + 1u;
                    if (muro_arena[fp + a] == 0u) { pc = tgt; }
                }
                case #{@op_jnz}u: {
                    let tgt = muro_bc_word(pc);
                    pc = pc + 1u;
                    if (muro_arena[fp + a] != 0u) { pc = tgt; }
                }
                case #{@op_switch}u: {
                    let tab = muro_bc_word(pc);
                    pc = pc + 1u;
                    let idx = min(muro_arena[fp + a], b);
                    pc = muro_bc_word(tab + idx);
                }
                case #{@op_store_roff}u: {
                    let w1 = muro_bc_word(pc);
                    pc = pc + 1u;
                    cp_dst = ret_dst + a;
                    cp_src = select(fp + b, muro_arena[fp + b], (w1 >> 16u) != 0u);
                    cp_cnt = w1 & 65535u;
                }
                case #{@op_call}u, #{@op_call_ret}u, #{@op_call_roff}u: {
                    let tgt = muro_bc_word(pc);
                    pc = pc + 1u;
                    if (csp < MURO_MAX_CALL_DEPTH) {
                        muro_cs_pc[csp] = pc;
                        muro_cs_fp[csp] = fp;
                        muro_cs_ret[csp] = ret_dst;
                        csp = csp + 1u;
                        if (op == #{@op_call}u) {
                            ret_dst = fp + a;
                        } else if (op == #{@op_call_roff}u) {
                            ret_dst = ret_dst + a;
                        }
                        fp = fp + b;
                        pc = tgt;
                    } else {
                        done = true;
                    }
                }
                case #{@op_ret}u, #{@op_ret_ptr}u, #{@op_ret_void}u: {
                    if (op != #{@op_ret_void}u) {
                        cp_dst = ret_dst;
                        cp_src = select(fp + a, muro_arena[fp + a], op == #{@op_ret_ptr}u);
                        cp_cnt = b;
                    }
                    do_pop = true;
                }
                default: {
                    done = true;
                }
            }
            if (cp_cnt > 0u) {
                muro_vm_copy(cp_dst, cp_src, cp_cnt);
            }
            if (do_pop) {
                if (csp == 0u) {
                    done = true;
                } else {
                    csp = csp - 1u;
                    pc = muro_cs_pc[csp];
                    fp = muro_cs_fp[csp];
                    ret_dst = muro_cs_ret[csp];
                }
            }
        }
    """
    |> String.trim_trailing()
  end

  # ---------------------------------------------------------------------
  # Small AST / signature utilities (matching Muro.Emit.Wgsl.Structured)
  # ---------------------------------------------------------------------

  defp check_u32_bound(words, _name) when is_integer(words) and words > 0 and words <= @u32_max,
    do: :ok

  defp check_u32_bound(words, name),
    do: {:error, "WGSL VM arena size #{words} for #{name} exceeds u32"}

  defp fn_sig(name, ctx) do
    case Map.fetch(ctx.runs, name) do
      :error ->
        {:error, "unknown definition #{name} in WGSL VM"}

      {:ok, defn} ->
        {lam_params, body} = lams(defn.body)
        {pi_params, ret_ast} = pis(defn.type)

        if length(lam_params) != length(pi_params) do
          {:error, "function #{name} is partially abstracted"}
        else
          live_mask = Enum.map(pi_params, fn {q, _, _} -> not erased_qty?(q) end)

          with {:ok, ret_ty} <- Structured.resolve_ty(ret_ast, ctx),
               {:ok, live_params, active_params} <-
                 resolve_live_params(lam_params, pi_params, ctx) do
            {:ok,
             %{
               body: body,
               live_mask: live_mask,
               params: live_params,
               active_params: active_params,
               all_param_names: MapSet.new(lam_params, &elem(&1, 2)),
               ret_ty: ret_ty
             }}
          end
        end
    end
  end

  defp resolve_live_params(lam_params, pi_params, ctx) do
    res =
      Enum.zip(lam_params, pi_params)
      |> Enum.reduce_while({:ok, [], %{}, 0}, fn {{_lq, _lty, lname}, {pq, pty_ast, _pname}},
                                                 {:ok, live_acc, act_acc, li} ->
        if erased_qty?(pq) do
          act_acc = if lname == "_", do: act_acc, else: Map.delete(act_acc, lname)
          {:cont, {:ok, live_acc, act_acc, li}}
        else
          case Structured.resolve_ty(pty_ast, ctx) do
            {:ok, pty} ->
              act_acc = if lname == "_", do: act_acc, else: Map.put(act_acc, lname, li)
              {:cont, {:ok, live_acc ++ [{lname, pty}], act_acc, li + 1}}

            {:error, _} = err ->
              {:halt, err}
          end
        end
      end)

    with {:ok, live_params, active_params, _} <- res do
      {:ok, live_params, active_params}
    end
  end

  defp maybe_bind_slot(env, name, s, ty, prov \\ :fresh),
    do: put_env(env, name, {:slot, s, ty}, prov)

  defp delete_shadowed_names(env, names),
    do: Enum.reduce(names, env, fn n, acc -> del_env(acc, n) end)

  defp ctor_live_mask(ctor), do: ctor.type |> pi_qtys() |> Enum.map(&(not erased_qty?(&1)))

  defp extract_pattern_binders(binders, live_mask, fields) do
    cond do
      length(binders) == length(live_mask) ->
        {rev_live, active_by_name, all_names, _li} =
          Enum.zip(binders, live_mask)
          |> Enum.reduce({[], %{}, MapSet.new(), 0}, fn {bname, is_live},
                                                        {live_acc, act_acc, names_acc, li} ->
            names_acc = if bname == "_", do: names_acc, else: MapSet.put(names_acc, bname)

            if is_live do
              act_acc = if bname == "_", do: act_acc, else: Map.put(act_acc, bname, li)
              {[bname | live_acc], act_acc, names_acc, li + 1}
            else
              act_acc = if bname == "_", do: act_acc, else: Map.delete(act_acc, bname)
              {live_acc, act_acc, names_acc, li}
            end
          end)

        live = Enum.reverse(rev_live)

        if length(live) == length(fields),
          do: {:ok, live, active_by_name, all_names},
          else: {:error, "constructor pattern arity mismatch"}

      length(binders) == length(fields) and Enum.all?(live_mask, & &1) ->
        {active_by_name, all_names} =
          binders
          |> Enum.with_index()
          |> Enum.reduce({%{}, MapSet.new()}, fn {bname, li}, {act_acc, names_acc} ->
            if bname == "_",
              do: {act_acc, names_acc},
              else: {Map.put(act_acc, bname, li), MapSet.put(names_acc, bname)}
          end)

        {:ok, binders, active_by_name, all_names}

      true ->
        {:error, "constructor pattern arity mismatch"}
    end
  end

  defp collect_mnat_chain(zbody, pred_name, sbody, idx, acc) do
    case unwrap_ann(sbody) do
      {:mnat, next_scrut, _mv, _mot, next_z, next_pred, next_s} ->
        case unwrap_ann(next_scrut) do
          {:var, ^pred_name} ->
            if pred_name != "_" and
                 (mentions_var?(pred_name, next_z) or
                    (pred_name != next_pred and mentions_var?(pred_name, next_s))) do
              :no
            else
              collect_mnat_chain(next_z, next_pred, next_s, idx + 1, [{idx, zbody} | acc])
            end

          _ ->
            :no
        end

      _ ->
        if idx >= 1 and (pred_name == "_" or not mentions_var?(pred_name, sbody)) do
          {:ok, Enum.reverse([{idx, zbody} | acc]), sbody}
        else
          :no
        end
    end
  end

  defp peel_lams({:lam, q, ty, name, body}, [arg | rest], acc),
    do: peel_lams(body, rest, [{q, ty, name, arg} | acc])

  defp peel_lams(body, [], acc), do: {:ok, Enum.reverse(acc), body}
  defp peel_lams(_, _, _), do: {:error, "lambda application arity mismatch"}

  defp lams(term, acc \\ [])
  defp lams({:lam, q, ty, name, body}, acc), do: lams(body, [{q, ty, name} | acc])
  defp lams(body, acc), do: {Enum.reverse(acc), body}

  defp pis(term, acc \\ [])
  defp pis({:pi, q, ty, name, body}, acc), do: pis(body, [{q, ty, name} | acc])
  defp pis(ret, acc), do: {Enum.reverse(acc), ret}

  defp pi_qtys({:pi, q, _, _, body}), do: [q | pi_qtys(body)]
  defp pi_qtys(_), do: []

  defp collect_apps({:app, f, a}, acc), do: collect_apps(f, [a | acc])
  defp collect_apps(head, acc), do: {head, acc}

  defp filter_live(args, mask) do
    args
    |> Enum.zip(mask)
    |> Enum.flat_map(fn
      {a, true} -> [a]
      {_, false} -> []
    end)
  end

  defp unwrap_ann({:ann, e, _}), do: unwrap_ann(e)
  defp unwrap_ann(e), do: e

  defp erased_qty?(:zero), do: true
  defp erased_qty?({:grade, 0, 0}), do: true
  defp erased_qty?(_), do: false

  defp nat_closed({:ann, e, _}), do: nat_closed(e)
  defp nat_closed(:ze), do: {:ok, 0}
  defp nat_closed({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_closed({:su, inner}) do
    case nat_closed(inner) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_closed(_), do: :error

  defp mentions_var?(name, {:var, name}), do: true
  defp mentions_var?(name, {:def, name}), do: true
  defp mentions_var?(_name, {:var, _}), do: false
  defp mentions_var?(_name, {:def, _}), do: false
  defp mentions_var?(name, {:ann, e, _}), do: mentions_var?(name, e)
  defp mentions_var?(name, {:lam, _, _, b, body}), do: b != name and mentions_var?(name, body)

  defp mentions_var?(name, {:letp, s, a, b, body}) do
    mentions_var?(name, s) or (a != name and b != name and mentions_var?(name, body))
  end

  defp mentions_var?(name, {:mnat, s, _, _, z, pn, sb}) do
    mentions_var?(name, s) or mentions_var?(name, z) or
      (pn != name and mentions_var?(name, sb))
  end

  defp mentions_var?(name, {:mdata, s, _, _, branches}) do
    mentions_var?(name, s) or
      Enum.any?(branches, fn {_, bs, b} -> name not in bs and mentions_var?(name, b) end)
  end

  defp mentions_var?(name, {:mopt, s, _, _, branches}) do
    mentions_var?(name, s) or
      Enum.any?(branches, fn {_, bs, b} -> name not in bs and mentions_var?(name, b) end)
  end

  defp mentions_var?(name, {:mwbool, s, _, _, branches}) do
    mentions_var?(name, s) or Enum.any?(branches, fn {_, _, b} -> mentions_var?(name, b) end)
  end

  defp mentions_var?(name, {:munit, s, _, _, u}),
    do: mentions_var?(name, s) or mentions_var?(name, u)

  defp mentions_var?(name, t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &mentions_var?(name, &1))

  defp mentions_var?(name, l) when is_list(l), do: Enum.any?(l, &mentions_var?(name, &1))
  defp mentions_var?(_, _), do: false
end
