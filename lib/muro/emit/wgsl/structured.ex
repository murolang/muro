defmodule Muro.Emit.Wgsl.Structured do
  @moduledoc false

  # Structured WGSL lowering for `gmap`, `gzip`, and `ggen` kernels beyond
  # the flat U32/U8/F32 single-expression fragment:
  #   * Exact 2-limb (`struct MuroU64 { lo: u32, hi: u32 }`) U64 and I64 ops:
  #     wrapping add/sub/mul, bitwise ops, guarded shifts (arithmetic right shift
  #     for I64), unsigned/signed comparisons, casts, and Opt-returning divi/remi.
  #   * Non-recursive flat data types (nullary enums as u32 tags, single-constructor
  #     structs as 4-byte-aligned WGSL structs) and pairs.
  #   * First-order helper `run` definitions emitted as WGSL `fn`s (no macro blowup).
  #   * Bounded iteration: self-tail-recursive `run` functions descending on a `Nat`
  #     parameter lowered to WGSL `loop`s.

  @wg 64
  @max_groups 65_535
  @u32_max 4_294_967_295
  @arena_word_threshold 24
  @loop_sp_reset_marker "__MURO_LOOP_SP_RESET__"
  @trust "// The WGSL backend is trusted generated code, covered by emit tests. There is no verified compilation."

  @wgsl_kw ~w(
    alias array atomic bool break case const const_assert continue continuing default
    diagnostic discard else enable f16 f32 f64 false fn for i32 i64 if let loop
    mat2x2 mat2x3 mat2x4 mat3x2 mat3x3 mat3x4 mat4x2 mat4x3 mat4x4 override ptr
    requires return sampler sampler_comparison struct switch texture_1d texture_2d
    texture_3d true u32 u64 var vec2 vec3 vec4 while as read write read_write
    function private workgroup uniform storage min max select bitcast abs clamp
    countLeadingZeros countOneBits countTrailingZeros reverseBits inverseSqrt
    params out main group lid muro_g muro_ix muro_groups Params
    muro_arena muro_sp MURO_ARENA_WORDS muro_a_alloc muro_a_copy muro_a_zero
  )

  @doc false
  def build(defn, book) when is_map(defn) and is_list(book) do
    erased_book = Muro.Grade.erase_book(book)
    ctx = init_ctx(erased_book)

    case check_hard_forbidden(defn.type) || check_hard_forbidden(defn.body) do
      nil ->
        case build_kernel(Muro.Grade.erase(defn), ctx) do
          {:error, {:nat_overflow, msg}} -> {:error, msg}
          other -> other
        end

      reason ->
        {:error, reason}
    end
  end

  defp init_ctx(book) do
    data_map =
      for %{kind: :data, name: name} = d <- book, into: %{} do
        {name, d}
      end

    run_map =
      for %{mode: :run, name: name} = d <- book, into: %{} do
        {name, d}
      end

    ctor_map =
      Enum.reduce(data_map, %{}, fn {dname, d}, acc ->
        Enum.with_index(d.ctors)
        |> Enum.reduce(acc, fn {ctor, idx}, acc2 ->
          Map.put(acc2, ctor.name, %{data: dname, index: idx, ctor: ctor})
        end)
      end)

    # Identify standard Nat primitives by actual definition identity via Muro.Emit.NatPrim,
    # never by bare name, so user redefinitions of pred/plus/minus/times compile as written.
    nat_prims =
      for name <- ~w(pred plus minus times),
          Map.has_key?(run_map, name),
          {:ok, op} <- [Muro.Emit.NatPrim.op_of(name, book)],
          into: %{} do
        {name, op}
      end

    %{
      book: book,
      data: data_map,
      runs: run_map,
      ctors: ctor_map,
      nat_prims: nat_prims
    }
  end

  defp check_hard_forbidden(term), do: hard_reason(term)

  defp hard_reason({:tensor, _, _}), do: "F32 is outside the U32 fragment"
  defp hard_reason({:addt, _, _}), do: "F32 is outside the U32 fragment"
  defp hard_reason({:packi, _, _}), do: "F32 is outside the U32 fragment"
  defp hard_reason(:addt), do: "F32 is outside the U32 fragment"
  defp hard_reason({:word, :cadd, _}), do: "addc is outside the U32 fragment"
  defp hard_reason({:word, :csub, _}), do: "subc is outside the U32 fragment"
  defp hard_reason({:word, :cmul, _}), do: "mulc is outside the U32 fragment"
  defp hard_reason({:word, :ton, _}), do: "toNat is outside the U32 fragment"
  defp hard_reason({:word, :link, _}), do: "wlink is outside the U32 fragment"
  defp hard_reason({:word, :law, _}), do: "wlaw is outside the U32 fragment"

  defp hard_reason(t) when is_tuple(t) do
    Enum.find_value(Tuple.to_list(t), &hard_reason/1)
  end

  defp hard_reason(t) when is_list(t) do
    Enum.find_value(t, &hard_reason/1)
  end

  defp hard_reason(_), do: nil

  defp build_kernel(defn, ctx) do
    {params, body} = lams(defn.body)

    case root_combinator(body) do
      {:ok, comb, args} ->
        assemble(defn.name, params, comb, args, ctx)

      :error ->
        {:error, "not a combinator kernel"}
    end
  end

  defp root_combinator(term) do
    case spine(term) do
      {name, args} when name in ~w(gmap gzip ggen) -> {:ok, name, args}
      _ -> :error
    end
  end

  defp assemble(name, params, comb, args, ctx) do
    with {:ok, spec} <- parse_spec(comb, args, ctx),
         {:ok, host} <- parse_host_params(params, spec, ctx),
         {:ok, wgsl, host_structs, arena_words} <- emit_shader(name, spec, host, ctx) do
      {:ok,
       Map.merge(host, %{
         status: :ok,
         name: name,
         reason: nil,
         wgsl: wgsl,
         wgsl_add: nil,
         spec: spec,
         structured: true,
         host_structs: host_structs,
         arena_words: arena_words
       })}
    end
  end

  defp parse_spec("gmap", [a, b, _n, f, xs], ctx) do
    with {:ok, ta} <- resolve_buf_ty(a, ctx),
         {:ok, tb} <- resolve_buf_ty(b, ctx),
         {:ok, x} <- var_name(xs),
         {:ok, f_body, pname} <- unary_fn_body(f, ta, ctx) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: tb,
         inputs: [{x, ta}],
         fun: {:map, pname, ta, f_body}
       }}
    end
  end

  defp parse_spec("gzip", [a, b, c, _n, xs, f, ys], ctx) do
    with {:ok, ta} <- resolve_buf_ty(a, ctx),
         {:ok, tb} <- resolve_buf_ty(b, ctx),
         {:ok, tc} <- resolve_buf_ty(c, ctx),
         {:ok, x} <- var_name(xs),
         {:ok, y} <- var_name(ys),
         {:ok, f_body, px, py} <- binary_fn_body(f, ta, tb, ctx) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: tc,
         inputs: [{x, ta}, {y, tb}],
         fun: {:zip, px, ta, py, tb, f_body}
       }}
    end
  end

  defp parse_spec("ggen", [a, n, f], ctx) do
    with {:ok, ta} <- resolve_buf_ty(a, ctx),
         {:ok, pname, body} <- one_lam(f) do
      {:ok,
       %{
         form: :element,
         out: :vec,
         elem: ta,
         inputs: [],
         out_len: n,
         fun: {:gen, pname, body}
       }}
    end
  end

  defp parse_spec(_, _, _), do: {:error, "not a combinator kernel"}

  # Storage buffer element types must be fixed-width (not unbounded Peano Nat).
  defp resolve_buf_ty(ast, ctx) do
    with {:ok, ty} <- resolve_ty(ast, ctx) do
      if fixed_width_ty?(ty),
        do: {:ok, ty},
        else: {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp fixed_width_ty?(k) when k in [:u8, :u32, :u64, :i64, :f32, :wbool, :unit], do: true
  defp fixed_width_ty?({:enum, _, _}), do: true
  defp fixed_width_ty?({:opt, k}) when k in [:u8, :u32, :u64, :i64], do: true
  defp fixed_width_ty?({:pair, a, b}), do: fixed_width_ty?(a) and fixed_width_ty?(b)

  defp fixed_width_ty?({:struct, _, _, fields}),
    do: Enum.all?(fields, fn {_, fty} -> fixed_width_ty?(fty) end)

  defp fixed_width_ty?(_), do: false

  defp unary_fn_body({:lam, _, _, pname, body}, _ta, _ctx), do: {:ok, body, pname}

  defp unary_fn_body(term, _ta, _ctx) do
    # Allow passing a named function directly: `gmap A B n myFn xs`
    case spine(term) do
      {fname, _} when is_binary(fname) ->
        {:ok, {:app, term, {:var, "__muro_elem_a"}}, "__muro_elem_a"}

      _ ->
        {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  defp binary_fn_body({:lam, _, _, px, {:lam, _, _, py, body}}, _ta, _tb, _ctx),
    do: {:ok, body, px, py}

  defp binary_fn_body(term, _ta, _tb, _ctx) do
    case spine(term) do
      {fname, _} when is_binary(fname) ->
        {:ok, {:app, {:app, term, {:var, "__muro_elem_a"}}, {:var, "__muro_elem_b"}},
         "__muro_elem_a", "__muro_elem_b"}

      _ ->
        {:error, "non-scalar body is outside the U32 fragment"}
    end
  end

  # ---------------------------------------------------------------------
  # Type resolution (4-byte-aligned WGSL storage types + flat u32 word counts)
  # ---------------------------------------------------------------------

  @doc false
  def resolve_ty(term, ctx, visiting \\ MapSet.new())

  def resolve_ty(:nat, _ctx, _vis), do: {:ok, :nat}
  def resolve_ty(:unit, _ctx, _vis), do: {:ok, :unit}
  def resolve_ty(:i64, _ctx, _vis), do: {:ok, :i64}
  def resolve_ty(:f32ty, _ctx, _vis), do: {:ok, :f32}

  def resolve_ty({:word, {:ty, k}, []}, _ctx, _vis) when k in [:u8, :u32, :u64, :i64],
    do: {:ok, k}

  def resolve_ty({:word, :bool, []}, _ctx, _vis), do: {:ok, :wbool}

  def resolve_ty({:word, {:optk, k}, []}, _ctx, _vis) when k in [:u8, :u32, :u64, :i64],
    do: {:ok, {:opt, k}}

  def resolve_ty({:word, :opt, [inner]}, ctx, vis) do
    with {:ok, k} <- resolve_ty(inner, ctx, vis) do
      if k in [:u8, :u32, :u64, :i64],
        do: {:ok, {:opt, k}},
        else: {:error, "unsupported Opt type"}
    end
  end

  def resolve_ty({:var, "U8"}, _ctx, _vis), do: {:ok, :u8}
  def resolve_ty({:var, "U32"}, _ctx, _vis), do: {:ok, :u32}
  def resolve_ty({:var, "U64"}, _ctx, _vis), do: {:ok, :u64}
  def resolve_ty({:var, "I64"}, _ctx, _vis), do: {:ok, :i64}
  def resolve_ty({:var, "F32"}, _ctx, _vis), do: {:ok, :f32}
  def resolve_ty({:var, "WBool"}, _ctx, _vis), do: {:ok, :wbool}
  def resolve_ty({:var, "Nat"}, _ctx, _vis), do: {:ok, :nat}
  def resolve_ty({:var, "Unit"}, _ctx, _vis), do: {:ok, :unit}

  def resolve_ty({:app, {:var, "Opt"}, inner}, ctx, vis) do
    with {:ok, k} <- resolve_ty(inner, ctx, vis) do
      if k in [:u8, :u32, :u64, :i64],
        do: {:ok, {:opt, k}},
        else: {:error, "unsupported Opt type"}
    end
  end

  def resolve_ty({:prod, a, b}, ctx, vis) do
    with {:ok, ta} <- resolve_ty(a, ctx, vis),
         {:ok, tb} <- resolve_ty(b, ctx, vis) do
      {:ok, {:pair, ta, tb}}
    end
  end

  def resolve_ty({:var, name}, ctx, vis) do
    case Map.fetch(ctx.data, name) do
      {:ok, %{params: [], indices: [], ctors: ctors}} ->
        if MapSet.member?(vis, name) do
          {:error, "recursive data #{name} is outside the WGSL fragment"}
        else
          vis2 = MapSet.put(vis, name)
          resolve_data_ctors(name, ctors, ctx, vis2)
        end

      {:ok, _} ->
        {:error, "parameterized or indexed data #{name} is outside the WGSL fragment"}

      :error ->
        {:error, "unsupported type #{name} in WGSL fragment"}
    end
  end

  def resolve_ty(_, _ctx, _vis), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp resolve_data_ctors(name, [], _ctx, _vis),
    do: {:error, "empty data #{name} is outside the WGSL fragment"}

  defp resolve_data_ctors(name, ctors, ctx, vis) do
    parsed =
      Enum.reduce_while(ctors, {:ok, []}, fn ctor, {:ok, acc} ->
        case ctor_live_fields(ctor.type, ctx, vis) do
          {:ok, fields} -> {:cont, {:ok, [{ctor.name, fields} | acc]}}
          {:error, _} = err -> {:halt, err}
        end
      end)

    with {:ok, rev_ctors} <- parsed do
      ctors_fields = Enum.reverse(rev_ctors)

      cond do
        Enum.all?(ctors_fields, fn {_cname, fs} -> fs == [] end) ->
          {:ok, {:enum, name, Enum.map(ctors_fields, &elem(&1, 0))}}

        length(ctors_fields) == 1 ->
          [{cname, fields}] = ctors_fields
          {:ok, {:struct, name, cname, fields}}

        true ->
          {:error, "multi-constructor payload data #{name} is outside the WGSL fragment"}
      end
    end
  end

  defp ctor_live_fields(ty, ctx, vis, acc \\ [])

  defp ctor_live_fields({:pi, qty, dom, fname, cod}, ctx, vis, acc) do
    if erased_qty?(qty) do
      ctor_live_fields(cod, ctx, vis, acc)
    else
      with {:ok, fty} <- resolve_ty(dom, ctx, vis) do
        ctor_live_fields(cod, ctx, vis, [{fname, fty} | acc])
      end
    end
  end

  defp ctor_live_fields(_ret, _ctx, _vis, acc), do: {:ok, Enum.reverse(acc)}

  @doc false
  def type_words(:u8), do: 1
  def type_words(:u32), do: 1
  def type_words(:f32), do: 1
  def type_words(:nat), do: 1
  def type_words({:nat, _}), do: 1
  def type_words(:unit), do: 1
  def type_words(:wbool), do: 1
  def type_words(:u64), do: 2
  def type_words(:i64), do: 2
  def type_words({:opt, k}) when k in [:u8, :u32], do: 2
  def type_words({:opt, k}) when k in [:u64, :i64], do: 3
  def type_words({:enum, _, _}), do: 1
  def type_words({:pair, a, b}), do: type_words(a) + type_words(b)

  def type_words({:struct, _, _, []}), do: 1

  def type_words({:struct, _, _, fields}),
    do: Enum.reduce(fields, 0, fn {_fn, fty}, acc -> acc + type_words(fty) end)

  # ---------------------------------------------------------------------
  # Host parameter classification
  # ---------------------------------------------------------------------

  defp parse_host_params(params, spec, ctx) do
    {entries, final_scope} = index_params(params)
    live = Enum.reject(entries, &erased_qty?(&1.qty))
    spec_input_names = MapSet.new(spec.inputs, &elem(&1, 0))

    classified =
      Enum.reduce_while(live, {:ok, [], [], []}, fn entry, {:ok, sc, inp, nats} ->
        case vec_elem_len(entry.ty) do
          {elem_ast, _len_ast} ->
            with {:ok, ety} <- resolve_buf_ty(elem_ast, ctx) do
              rec = %{id: entry.id, name: entry.name, kind: ety, len_ref: entry.len_ref}
              {:cont, {:ok, sc, inp ++ [rec], nats}}
            else
              {:error, _} = err -> {:halt, err}
            end

          nil ->
            if entry.ty == :nat do
              rec = %{id: entry.id, name: entry.name}
              {:cont, {:ok, sc, inp, nats ++ [rec]}}
            else
              case resolve_ty(entry.ty, ctx) do
                {:ok, sty} when sty in [:u8, :u32, :u64, :i64, :f32] ->
                  rec = %{id: entry.id, name: entry.name, kind: sty}
                  {:cont, {:ok, sc ++ [rec], inp, nats}}

                _ ->
                  {:halt, {:error, "unsupported host parameter #{entry.name} in WGSL fragment"}}
              end
            end
        end
      end)

    with {:ok, scalars, inputs, nats} <- classified do
      host_in_names = MapSet.new(inputs, & &1.name)
      inputs_by_id = Map.new(inputs, &{&1.id, &1})
      nats_by_id = Map.new(nats, &{&1.id, &1})

      active_inputs =
        Enum.reduce_while(Enum.uniq_by(spec.inputs, &elem(&1, 0)), {:ok, %{}}, fn
          {name, kind}, {:ok, acc} ->
            with {:ok, id} <- Map.fetch(final_scope, name),
                 %{kind: ^kind} <- Map.get(inputs_by_id, id) do
              {:cont, {:ok, Map.put(acc, name, id)}}
            else
              _ -> {:halt, :error}
            end
        end)

      cond do
        host_in_names != spec_input_names ->
          {:error, "not a combinator kernel"}

        active_inputs == :error ->
          {:error, "not a combinator kernel"}

        true ->
          {:ok, input_ids} = active_inputs

          # Determine which live Nat params are vector lengths of active uploaded vectors
          # by positional parameter id (matching Muro.Emit.Wgsl).
          active_vecs =
            input_ids
            |> Map.values()
            |> Enum.uniq()
            |> Enum.map(&Map.fetch!(inputs_by_id, &1))

          active_vec_len_ids = vec_len_param_ids(active_vecs)

          dispatch =
            case spec.inputs do
              [{iname, _} | _] ->
                {:input, Map.fetch!(input_ids, iname)}

              [] ->
                out_ref = Muro.Emit.Wgsl.resolve_len(spec.out_len, final_scope)

                case out_ref do
                  {:param, id} ->
                    if Map.has_key?(nats_by_id, id), do: {:nat, id}, else: :missing

                  _ ->
                    :missing
                end
            end

          if dispatch == :missing do
            {:error, "not a combinator kernel"}
          else
            # Any live Nat that is NOT the length of an active vector (and not solely the
            # dispatch length when dispatch == {:nat, id}) becomes a u32 uniform scalar.
            {scalar_nats, omitted_nat_ids} =
              Enum.reduce(nats, {[], MapSet.new()}, fn nat, {sn, om} ->
                is_len = MapSet.member?(active_vec_len_ids, nat.id)
                is_disp = dispatch == {:nat, nat.id}

                cond do
                  is_len and not is_disp -> {sn, MapSet.put(om, nat.id)}
                  is_disp -> {sn, om}
                  true -> {sn ++ [%{id: nat.id, name: nat.name, kind: :nat}], om}
                end
              end)

            all_scalars =
              Enum.filter(live, fn e ->
                Enum.any?(scalars, &(&1.id == e.id)) or Enum.any?(scalar_nats, &(&1.id == e.id))
              end)
              |> Enum.map(fn e ->
                Enum.find(scalars ++ scalar_nats, &(&1.id == e.id))
              end)

            sig =
              Enum.flat_map(live, fn e ->
                cond do
                  MapSet.member?(omitted_nat_ids, e.id) ->
                    []

                  dispatch == {:nat, e.id} ->
                    [%{id: e.id, role: :nat, name: e.name}]

                  match?(%{}, Enum.find(all_scalars, &(&1.id == e.id))) ->
                    s = Enum.find(all_scalars, &(&1.id == e.id))
                    [%{id: e.id, role: :word, name: e.name, kind: s.kind}]

                  match?(%{}, Map.get(inputs_by_id, e.id)) ->
                    v = Map.fetch!(inputs_by_id, e.id)
                    [%{id: e.id, role: :vec, name: e.name, kind: v.kind, len_ref: v.len_ref}]

                  true ->
                    []
                end
              end)

            {:ok,
             %{
               form: spec.form,
               out: spec.out,
               elem: spec.elem,
               scalars: Enum.map(all_scalars, fn %{name: n, kind: k} -> {n, k} end),
               scalar_entries: all_scalars,
               inputs: Enum.map(inputs, fn %{name: n, kind: k} -> {n, k} end),
               inputs_by_id: inputs_by_id,
               nats_by_id: nats_by_id,
               final_scope: final_scope,
               input_ids: input_ids,
               sig: sig,
               identity: nil,
               dispatch: dispatch
             }}
          end
      end
    end
  end

  defp index_params(params) do
    {rev, scope} =
      params
      |> Enum.with_index()
      |> Enum.reduce({[], %{}}, fn {{qty, ty, name}, id}, {acc, scope} ->
        len_ref =
          case vec_elem_len(ty) do
            {_elem, len} -> Muro.Emit.Wgsl.resolve_len(len, scope)
            nil -> nil
          end

        entry = %{id: id, qty: qty, ty: ty, name: name, len_ref: len_ref}
        {[entry | acc], Map.put(scope, name, id)}
      end)

    {Enum.reverse(rev), scope}
  end

  defp vec_len_param_ids(vecs) do
    Enum.reduce(vecs, MapSet.new(), fn entry, acc ->
      collect_len_params(entry.len_ref, acc)
    end)
  end

  defp collect_len_params({:param, id}, acc), do: MapSet.put(acc, id)
  defp collect_len_params({:su, inner}, acc), do: collect_len_params(inner, acc)
  defp collect_len_params(_, acc), do: acc

  defp vec_elem_len({:app, {:app, {:var, "Vec"}, elem}, len}), do: {elem, len}
  defp vec_elem_len(_), do: nil

  # ---------------------------------------------------------------------
  # Shader Emission
  # ---------------------------------------------------------------------

  defp emit_shader(name, spec, host, ctx) do
    st0 = %{
      ctx: ctx,
      tmp: 0,
      used_u64: false,
      used_u64_ops: MapSet.new(),
      used_opt_u32: false,
      used_opt_u64: false,
      used_u32_div: false,
      used_u32_rem: false,
      used_u8_div: false,
      used_u8_rem: false,
      used_shl_8: false,
      used_shr_8: false,
      used_shl_32: false,
      used_shr_32: false,
      structs: %{},
      struct_order: [],
      struct_wgsl_taken: MapSet.new(),
      pairs: %{},
      pair_order: [],
      fns: %{},
      fn_order: [],
      fn_wgsl_names: MapSet.new(),
      compiling: MapSet.new(),
      arena_used: false,
      arena_cur: 0,
      arena_peak: 0,
      arena_loads: %{},
      arena_load_order: [],
      arena_stores: %{},
      arena_store_order: [],
      arena_buf_loads: %{},
      arena_buf_load_order: [],
      arena_buf_stores: %{},
      arena_buf_store_order: []
    }

    # Register input/output/scalar types upfront.
    st =
      Enum.reduce([spec.elem | Enum.map(spec.inputs, &elem(&1, 1))], st0, fn ty, acc ->
        register_type(ty, acc)
      end)

    st =
      Enum.reduce(host.scalars, st, fn {_n, k}, acc ->
        register_type(k, acc)
      end)

    {fields, scalar_env_map} = build_param_fields(host.scalar_entries, host.final_scope)
    unique_inputs = Enum.uniq_by(spec.inputs, &elem(&1, 0))
    buf_map = build_buf_renames(Enum.map(unique_inputs, &elem(&1, 0)))

    env0 = bind_dispatch_nat(scalar_env_map, host)

    {env, init_lines, body_ast, ret_ty, st} =
      case spec.fun do
        {:map, pname, ta, body} ->
          [{x, _}] = spec.inputs
          bx = Map.fetch!(buf_map, x)
          vname = "_muro_in0"
          {load_lines, env1, st1} = bind_loaded(vname, "#{bx}[muro_ix]", ta, pname, env0, st)
          {env1, load_lines, body, spec.elem, st1}

        {:zip, px, ta, py, tb, body} ->
          [{x, _}, {y, _}] = spec.inputs
          bx = Map.fetch!(buf_map, x)
          by = Map.fetch!(buf_map, y)
          {l1, env1, st1} = bind_loaded("_muro_in0", "#{bx}[muro_ix]", ta, px, env0, st)
          {l2, env2, st2} = bind_loaded("_muro_in1", "#{by}[muro_ix]", tb, py, env1, st1)
          {env2, l1 ++ l2, body, spec.elem, st2}

        {:gen, pname, body} ->
          {Map.put(env0, pname, {:index, "muro_ix", :u32}), [], body, spec.elem, st}
      end

    with {:ok, body_lines, body_expr, body_ty, st} <-
           compile_expr(body_ast, env, ret_ty, st, nil),
         :ok <- check_type_compat(body_ty, ret_ty) do
      st = register_type(ret_ty, st)

      {store_expr, st} =
        if arena_ty?(ret_ty) do
          {fn_name, st} = ensure_arena_buf_load(ret_ty, st)
          {"#{fn_name}(#{body_expr})", %{st | arena_used: true}}
        else
          {to_store_expr(body_expr, ret_ty), st}
        end

      out_at = 1 + length(unique_inputs)

      arena_words =
        if st.arena_used do
          max(16, div(st.arena_peak + 15, 16) * 16)
        else
          0
        end

      input_decls =
        unique_inputs
        |> Enum.with_index(1)
        |> Enum.map_join("\n", fn {{iname, ity}, bind_idx} ->
          "@group(0) @binding(#{bind_idx}) var<storage, read> #{Map.fetch!(buf_map, iname)}: array<#{store_wgsl_ty(ity, st)}>;"
        end)

      params_rows = Enum.map_join(fields, "\n", fn {f, _} -> "    #{f}: u32," end)

      preamble =
        [
          @trust,
          "// #{name}: structured kernel. Workgroup #{@wg}. Guard: muro_ix >= n.",
          runtime_helpers(st),
          struct_defs(st),
          arena_decls_and_helpers(st, out_at + 1, arena_words),
          fn_defs(st),
          groups_fn(),
          "struct Params {\n#{params_rows}\n};",
          "@group(0) @binding(0) var<uniform> params: Params;",
          input_decls,
          "@group(0) @binding(#{out_at}) var<storage, read_write> out: array<#{store_wgsl_ty(ret_ty, st)}>;"
        ]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")

      sp_init = if arena_words > 0, do: ["muro_sp = muro_ix * MURO_ARENA_WORDS;"], else: []

      body_block =
        (sp_init ++ init_lines ++ body_lines ++ ["out[muro_ix] = #{store_expr};"])
        |> Enum.map_join("\n", &"    #{&1}")

      main_fn = """
      @compute @workgroup_size(#{@wg})
      fn main(
          @builtin(workgroup_id) group: vec3<u32>,
          @builtin(local_invocation_id) lid: vec3<u32>,
      ) {
          let muro_g = group.y * #{@max_groups}u + group.x;
          if (muro_g >= muro_groups(params.n)) { return; }
          let muro_ix = muro_g * #{@wg}u + lid.x;
          if (muro_ix >= params.n) { return; }
      #{body_block}
      }
      """

      host_structs = collect_host_structs([spec.elem | Enum.map(host.inputs, &elem(&1, 1))])
      {:ok, preamble <> "\n\n" <> main_fn, host_structs, arena_words}
    end
  end

  defp bind_loaded(vname, load_expr, :u8, pname, env, st) do
    {["let #{vname}: u32 = (#{load_expr} & 255u);"], Map.put(env, pname, {:val, vname, :u8}), st}
  end

  defp bind_loaded(vname, load_expr, :wbool, pname, env, st) do
    {["let #{vname}: bool = (#{load_expr} != 0u);"], Map.put(env, pname, {:val, vname, :wbool}),
     st}
  end

  defp bind_loaded(vname, load_expr, ty, pname, env, st) do
    cond do
      arena_ty?(ty) ->
        w = type_words(ty)
        {fn_name, st} = ensure_arena_buf_store(ty, st)
        st = arena_note_alloc(st, w)

        lines = [
          "let #{vname}: u32 = muro_a_alloc(#{w}u);",
          "#{fn_name}(#{vname}, #{load_expr});"
        ]

        {lines, Map.put(env, pname, {:val, vname, ty}), st}

      large_struct_ty?(ty) ->
        {["var #{vname} = #{load_expr};"], Map.put(env, pname, {:var_val, vname, ty}), st}

      true ->
        {["let #{vname} = #{load_expr};"], Map.put(env, pname, {:val, vname, ty}), st}
    end
  end

  defp arena_ty?({:struct, _, _, [_ | _]} = ty), do: type_words(ty) >= @arena_word_threshold
  defp arena_ty?({:pair, _, _} = ty), do: type_words(ty) >= @arena_word_threshold
  defp arena_ty?(_), do: false

  defp large_struct_ty?({:struct, _, _, [_ | _]} = ty) do
    w = type_words(ty)
    w >= 8 and w < @arena_word_threshold
  end

  defp large_struct_ty?(_), do: false

  defp arena_note_alloc(st, words) when words > 0 do
    cur = st.arena_cur + words
    %{st | arena_used: true, arena_cur: cur, arena_peak: max(st.arena_peak, cur)}
  end

  defp arena_note_alloc(st, _words), do: st

  defp arena_note_call(st, callee_peak, ret_keep) when callee_peak > 0 do
    peak = max(st.arena_peak, st.arena_cur + callee_peak)
    cur = st.arena_cur + ret_keep
    %{st | arena_used: true, arena_cur: cur, arena_peak: max(peak, cur)}
  end

  defp arena_note_call(st, _callee_peak, _ret_keep), do: st

  defp arena_addr(base, 0), do: base
  defp arena_addr(base, off), do: "(#{base} + #{off}u)"

  defp struct_field_offsets(fields) do
    {rev, _} =
      Enum.reduce(Enum.with_index(fields), {[], 0}, fn {{fname, fty}, idx}, {acc, off} ->
        {[{idx, fname, fty, off} | acc], off + type_words(fty)}
      end)

    Enum.reverse(rev)
  end

  defp val_wgsl_ty(ty, st) do
    if arena_ty?(ty), do: "u32", else: wgsl_ty(ty, st)
  end

  defp arena_decls_and_helpers(_st, _binding_idx, 0), do: ""

  defp arena_decls_and_helpers(st, binding_idx, arena_words) do
    base = """
    const MURO_ARENA_WORDS: u32 = #{arena_words}u;
    @group(0) @binding(#{binding_idx}) var<storage, read_write> muro_arena: array<u32>;
    var<private> muro_sp: u32;

    fn muro_a_alloc(words: u32) -> u32 {
        let p = muro_sp;
        muro_sp = muro_sp + words;
        return p;
    }

    fn muro_a_copy(dst: u32, src: u32, words: u32) {
        if (dst != src) {
            for (var k: u32 = 0u; k < words; k = k + 1u) {
                muro_arena[dst + k] = muro_arena[src + k];
            }
        }
    }

    fn muro_a_zero(words: u32) -> u32 {
        let p = muro_sp;
        muro_sp = muro_sp + words;
        for (var k: u32 = 0u; k < words; k = k + 1u) {
            muro_arena[p + k] = 0u;
        }
        return p;
    }
    """

    loads = Enum.map(st.arena_load_order, fn k -> elem(Map.fetch!(st.arena_loads, k), 1) end)
    stores = Enum.map(st.arena_store_order, fn k -> elem(Map.fetch!(st.arena_stores, k), 1) end)

    buf_loads =
      Enum.map(st.arena_buf_load_order, fn k -> elem(Map.fetch!(st.arena_buf_loads, k), 1) end)

    buf_stores =
      Enum.map(st.arena_buf_store_order, fn k -> elem(Map.fetch!(st.arena_buf_stores, k), 1) end)

    ([String.trim_trailing(base)] ++ loads ++ stores ++ buf_loads ++ buf_stores)
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp emit_arena_load_expr(ptr_expr, ty, st) do
    st = %{st | arena_used: true}

    cond do
      arena_ty?(ty) ->
        {ptr_expr, st}

      ty in [:u32, :nat, :unit] or match?({:nat, _}, ty) or match?({:enum, _, _}, ty) or
          match?({:struct, _, _, []}, ty) ->
        {"muro_arena[#{ptr_expr}]", st}

      ty == :u8 ->
        {"(muro_arena[#{ptr_expr}] & 255u)", st}

      ty == :wbool ->
        {"(muro_arena[#{ptr_expr}] != 0u)", st}

      ty == :f32 ->
        {"bitcast<f32>(muro_arena[#{ptr_expr}])", st}

      true ->
        {fn_name, st} = ensure_arena_load(ty, st)
        {"#{fn_name}(#{ptr_expr})", st}
    end
  end

  defp emit_arena_store_lines(ptr_expr, val_expr, ty, st) do
    st = %{st | arena_used: true}

    cond do
      arena_ty?(ty) ->
        {["muro_a_copy(#{ptr_expr}, #{val_expr}, #{type_words(ty)}u);"], st}

      ty in [:u32, :nat, :unit] or match?({:nat, _}, ty) or match?({:enum, _, _}, ty) or
          match?({:struct, _, _, []}, ty) ->
        {["muro_arena[#{ptr_expr}] = #{val_expr};"], st}

      ty == :u8 ->
        {["muro_arena[#{ptr_expr}] = (#{val_expr} & 255u);"], st}

      ty == :wbool ->
        {["muro_arena[#{ptr_expr}] = select(0u, 1u, #{val_expr});"], st}

      ty == :f32 ->
        {["muro_arena[#{ptr_expr}] = bitcast<u32>(#{val_expr});"], st}

      true ->
        {fn_name, st} = ensure_arena_store(ty, st)
        {["#{fn_name}(#{ptr_expr}, #{val_expr});"], st}
    end
  end

  defp arena_helper_key(:u64, _st), do: {:u64, "u64"}
  defp arena_helper_key(:i64, _st), do: {:u64, "u64"}
  defp arena_helper_key({:opt, k}, _st) when k in [:u8, :u32], do: {:opt_u32, "opt_u32"}
  defp arena_helper_key({:opt, k}, _st) when k in [:u64, :i64], do: {:opt_u64, "opt_u64"}

  defp arena_helper_key({:struct, name, _, _}, st) do
    {wname, _} = Map.fetch!(st.structs, name)
    {{:struct, name}, wname}
  end

  defp arena_helper_key({:pair, a, b}, st) do
    {pname, _} = Map.fetch!(st.pairs, pair_key(a, b))
    {{:pair, a, b}, pname}
  end

  defp ensure_arena_load(ty, st) do
    st = register_type(ty, st)
    {key, tag} = arena_helper_key(ty, st)

    case Map.get(st.arena_loads, key) do
      {fn_name, _src} ->
        {fn_name, st}

      nil ->
        fn_name = "muro_a_load_#{tag}"

        {src, st} =
          case ty do
            k when k in [:u64, :i64] ->
              {"""
               fn #{fn_name}(p: u32) -> MuroU64 {
                   return MuroU64(muro_arena[p], muro_arena[p + 1u]);
               }\
               """, st}

            {:opt, k} when k in [:u8, :u32] ->
              {"""
               fn #{fn_name}(p: u32) -> MuroOptU32 {
                   return MuroOptU32(muro_arena[p], muro_arena[p + 1u]);
               }\
               """, st}

            {:opt, k} when k in [:u64, :i64] ->
              {"""
               fn #{fn_name}(p: u32) -> MuroOptU64 {
                   return MuroOptU64(muro_arena[p], MuroU64(muro_arena[p + 1u], muro_arena[p + 2u]));
               }\
               """, st}

            {:struct, _name, _ctor, fields} ->
              wname = wgsl_ty(ty, st)

              {exprs, st} =
                Enum.map_reduce(struct_field_offsets(fields), st, fn {_i, _fn, fty, off}, acc ->
                  load_field_for_struct(arena_addr("p", off), fty, acc, false)
                end)

              {"""
               fn #{fn_name}(p: u32) -> #{wname} {
                   return #{wname}(#{Enum.join(exprs, ", ")});
               }\
               """, st}

            {:pair, ta, tb} ->
              pname = wgsl_ty(ty, st)
              {e1, st} = load_field_for_struct("p", ta, st, false)
              {e2, st} = load_field_for_struct(arena_addr("p", type_words(ta)), tb, st, false)

              {"""
               fn #{fn_name}(p: u32) -> #{pname} {
                   return #{pname}(#{e1}, #{e2});
               }\
               """, st}
          end

        st = %{
          st
          | arena_used: true,
            arena_loads: Map.put(st.arena_loads, key, {fn_name, src}),
            arena_load_order: st.arena_load_order ++ [key]
        }

        {fn_name, st}
    end
  end

  defp ensure_arena_store(ty, st) do
    st = register_type(ty, st)
    {key, tag} = arena_helper_key(ty, st)

    case Map.get(st.arena_stores, key) do
      {fn_name, _src} ->
        {fn_name, st}

      nil ->
        fn_name = "muro_a_store_#{tag}"

        {src, st} =
          case ty do
            k when k in [:u64, :i64] ->
              {"""
               fn #{fn_name}(p: u32, v: MuroU64) {
                   muro_arena[p] = v.lo;
                   muro_arena[p + 1u] = v.hi;
               }\
               """, st}

            {:opt, k} when k in [:u8, :u32] ->
              {"""
               fn #{fn_name}(p: u32, v: MuroOptU32) {
                   muro_arena[p] = v.tag;
                   muro_arena[p + 1u] = v.val;
               }\
               """, st}

            {:opt, k} when k in [:u64, :i64] ->
              {"""
               fn #{fn_name}(p: u32, v: MuroOptU64) {
                   muro_arena[p] = v.tag;
                   muro_arena[p + 1u] = v.val.lo;
                   muro_arena[p + 2u] = v.val.hi;
               }\
               """, st}

            {:struct, _name, _ctor, fields} ->
              wname = wgsl_ty(ty, st)

              {lines_list, st} =
                Enum.map_reduce(struct_field_offsets(fields), st, fn {i, _fn, fty, off}, acc ->
                  store_field_from_struct(arena_addr("p", off), "v.f#{i}", fty, acc, false)
                end)

              body = lines_list |> List.flatten() |> Enum.map_join("\n", &"    #{&1}")

              {"""
               fn #{fn_name}(p: u32, v: #{wname}) {
               #{body}
               }\
               """, st}

            {:pair, ta, tb} ->
              pname = wgsl_ty(ty, st)
              {l1, st} = store_field_from_struct("p", "v.fst", ta, st, false)

              {l2, st} =
                store_field_from_struct(arena_addr("p", type_words(ta)), "v.snd", tb, st, false)

              body = (l1 ++ l2) |> Enum.map_join("\n", &"    #{&1}")

              {"""
               fn #{fn_name}(p: u32, v: #{pname}) {
               #{body}
               }\
               """, st}
          end

        st = %{
          st
          | arena_used: true,
            arena_stores: Map.put(st.arena_stores, key, {fn_name, src}),
            arena_store_order: st.arena_store_order ++ [key]
        }

        {fn_name, st}
    end
  end

  defp ensure_arena_buf_load(ty, st) do
    st = register_type(ty, st)
    {key, tag} = arena_helper_key(ty, st)

    case Map.get(st.arena_buf_loads, key) do
      {fn_name, _src} ->
        {fn_name, st}

      nil ->
        fn_name = "muro_a_bload_#{tag}"

        {src, st} =
          case ty do
            {:struct, _name, _ctor, fields} ->
              wname = wgsl_ty(ty, st)

              {exprs, st} =
                Enum.map_reduce(struct_field_offsets(fields), st, fn {_i, _fn, fty, off}, acc ->
                  load_field_for_struct(arena_addr("p", off), fty, acc, true)
                end)

              {"""
               fn #{fn_name}(p: u32) -> #{wname} {
                   return #{wname}(#{Enum.join(exprs, ", ")});
               }\
               """, st}

            {:pair, ta, tb} ->
              pname = wgsl_ty(ty, st)
              {e1, st} = load_field_for_struct("p", ta, st, true)
              {e2, st} = load_field_for_struct(arena_addr("p", type_words(ta)), tb, st, true)

              {"""
               fn #{fn_name}(p: u32) -> #{pname} {
                   return #{pname}(#{e1}, #{e2});
               }\
               """, st}
          end

        st = %{
          st
          | arena_used: true,
            arena_buf_loads: Map.put(st.arena_buf_loads, key, {fn_name, src}),
            arena_buf_load_order: st.arena_buf_load_order ++ [key]
        }

        {fn_name, st}
    end
  end

  defp ensure_arena_buf_store(ty, st) do
    st = register_type(ty, st)
    {key, tag} = arena_helper_key(ty, st)

    case Map.get(st.arena_buf_stores, key) do
      {fn_name, _src} ->
        {fn_name, st}

      nil ->
        fn_name = "muro_a_bstore_#{tag}"

        {src, st} =
          case ty do
            {:struct, _name, _ctor, fields} ->
              wname = wgsl_ty(ty, st)

              {lines_list, st} =
                Enum.map_reduce(struct_field_offsets(fields), st, fn {i, _fn, fty, off}, acc ->
                  store_field_from_struct(arena_addr("p", off), "v.f#{i}", fty, acc, true)
                end)

              body = lines_list |> List.flatten() |> Enum.map_join("\n", &"    #{&1}")

              {"""
               fn #{fn_name}(p: u32, v: #{wname}) {
               #{body}
               }\
               """, st}

            {:pair, ta, tb} ->
              pname = wgsl_ty(ty, st)
              {l1, st} = store_field_from_struct("p", "v.fst", ta, st, true)

              {l2, st} =
                store_field_from_struct(arena_addr("p", type_words(ta)), "v.snd", tb, st, true)

              body = (l1 ++ l2) |> Enum.map_join("\n", &"    #{&1}")

              {"""
               fn #{fn_name}(p: u32, v: #{pname}) {
               #{body}
               }\
               """, st}
          end

        st = %{
          st
          | arena_used: true,
            arena_buf_stores: Map.put(st.arena_buf_stores, key, {fn_name, src}),
            arena_buf_store_order: st.arena_buf_store_order ++ [key]
        }

        {fn_name, st}
    end
  end

  defp load_field_for_struct(addr, :wbool, st, _buf?),
    do: {"muro_arena[#{addr}]", %{st | arena_used: true}}

  defp load_field_for_struct(addr, :u8, st, _buf?),
    do: {"(muro_arena[#{addr}] & 255u)", %{st | arena_used: true}}

  defp load_field_for_struct(addr, fty, st, true) do
    if arena_ty?(fty) do
      {fn_name, st} = ensure_arena_buf_load(fty, st)
      {"#{fn_name}(#{addr})", st}
    else
      emit_arena_load_expr(addr, fty, st)
    end
  end

  defp load_field_for_struct(addr, fty, st, false), do: emit_arena_load_expr(addr, fty, st)

  defp store_field_from_struct(addr, val_expr, :wbool, st, _buf?),
    do: {["muro_arena[#{addr}] = #{val_expr};"], %{st | arena_used: true}}

  defp store_field_from_struct(addr, val_expr, :u8, st, _buf?),
    do: {["muro_arena[#{addr}] = (#{val_expr} & 255u);"], %{st | arena_used: true}}

  defp store_field_from_struct(addr, val_expr, fty, st, true) do
    if arena_ty?(fty) do
      {fn_name, st} = ensure_arena_buf_store(fty, st)
      {["#{fn_name}(#{addr}, #{val_expr});"], st}
    else
      emit_arena_store_lines(addr, val_expr, fty, st)
    end
  end

  defp store_field_from_struct(addr, val_expr, fty, st, false),
    do: emit_arena_store_lines(addr, val_expr, fty, st)

  defp to_store_expr(expr, :u8), do: "(#{expr} & 255u)"
  defp to_store_expr(expr, :wbool), do: "select(0u, 1u, #{expr})"
  defp to_store_expr(expr, _ty), do: expr

  defp from_store_expr(expr, :u8), do: "(#{expr} & 255u)"
  defp from_store_expr(expr, :wbool), do: "(#{expr} != 0u)"
  defp from_store_expr(expr, _ty), do: expr

  defp collect_host_structs(types) do
    {order, _seen} = Enum.reduce(types, {[], MapSet.new()}, &collect_struct_deps/2)
    order
  end

  defp collect_struct_deps({:struct, name, ctor, fields} = ty, {order, seen}) do
    if MapSet.member?(seen, name) do
      {order, seen}
    else
      {order, seen} =
        Enum.reduce(fields, {order, MapSet.put(seen, name)}, fn {_fn, fty}, acc ->
          collect_struct_deps(fty, acc)
        end)

      {order ++ [%{name: name, ctor: ctor, fields: fields, words: type_words(ty)}], seen}
    end
  end

  defp collect_struct_deps({:pair, a, b}, acc) do
    acc = collect_struct_deps(a, acc)
    collect_struct_deps(b, acc)
  end

  defp collect_struct_deps(_, acc), do: acc

  # ---------------------------------------------------------------------
  # Type registration & WGSL type spelling
  # ---------------------------------------------------------------------

  defp register_type(ty, st) when ty in [:u64, :i64], do: %{st | used_u64: true}

  defp register_type({:opt, k}, st) when k in [:u8, :u32],
    do: %{st | used_opt_u32: true}

  defp register_type({:opt, k}, st) when k in [:u64, :i64],
    do: %{st | used_u64: true, used_opt_u64: true}

  defp register_type({:struct, name, _ctor, fields} = ty, st) do
    if Map.has_key?(st.structs, name) do
      st
    else
      st =
        Enum.reduce(fields, st, fn {_fn, fty}, acc ->
          register_type(fty, acc)
        end)

      {wname, taken} =
        if fields == [] do
          {"u32", st.struct_wgsl_taken}
        else
          fresh = fresh_ident("MuroD_#{safe_ident(name)}", st.struct_wgsl_taken)
          {fresh, MapSet.put(st.struct_wgsl_taken, fresh)}
        end

      %{
        st
        | structs: Map.put(st.structs, name, {wname, ty}),
          struct_order: st.struct_order ++ [name],
          struct_wgsl_taken: taken
      }
    end
  end

  defp register_type({:pair, a, b} = ty, st) do
    key = pair_key(a, b)

    if Map.has_key?(st.pairs, key) do
      st
    else
      st = register_type(a, st)
      st = register_type(b, st)
      pname = "MuroPair_#{map_size(st.pairs)}"

      %{
        st
        | pairs: Map.put(st.pairs, key, {pname, ty}),
          pair_order: st.pair_order ++ [key]
      }
    end
  end

  defp register_type(_, st), do: st

  defp pair_key(a, b), do: {a, b}

  defp wgsl_ty(:u8, _st), do: "u32"
  defp wgsl_ty(:u32, _st), do: "u32"
  defp wgsl_ty(:nat, _st), do: "u32"
  defp wgsl_ty({:nat, _}, _st), do: "u32"
  defp wgsl_ty(:unit, _st), do: "u32"
  defp wgsl_ty(:f32, _st), do: "f32"
  defp wgsl_ty(:wbool, _st), do: "bool"
  defp wgsl_ty(:u64, _st), do: "MuroU64"
  defp wgsl_ty(:i64, _st), do: "MuroU64"
  defp wgsl_ty({:opt, k}, _st) when k in [:u8, :u32], do: "MuroOptU32"
  defp wgsl_ty({:opt, k}, _st) when k in [:u64, :i64], do: "MuroOptU64"
  defp wgsl_ty({:enum, _, _}, _st), do: "u32"
  defp wgsl_ty({:struct, _, _, []}, _st), do: "u32"

  defp wgsl_ty({:struct, name, _, _}, st) do
    {wname, _ty} = Map.fetch!(st.structs, name)
    wname
  end

  defp wgsl_ty({:pair, a, b}, st) do
    {pname, _} = Map.fetch!(st.pairs, pair_key(a, b))
    pname
  end

  defp store_wgsl_ty(:wbool, _st), do: "u32"
  defp store_wgsl_ty(ty, st), do: wgsl_ty(ty, st)

  defp struct_defs(st) do
    data_structs =
      for name <- st.struct_order,
          {wname, {:struct, ^name, _ctor, fields}} = Map.fetch!(st.structs, name),
          fields != [] do
        rows =
          fields
          |> Enum.with_index()
          |> Enum.map_join("\n", fn {{_fname, fty}, i} ->
            "    f#{i}: #{store_wgsl_ty(fty, st)},"
          end)

        "struct #{wname} {\n#{rows}\n};"
      end

    pair_structs =
      for key <- st.pair_order do
        {pname, {:pair, a, b}} = Map.fetch!(st.pairs, key)

        "struct #{pname} {\n    fst: #{store_wgsl_ty(a, st)},\n    snd: #{store_wgsl_ty(b, st)},\n};"
      end

    Enum.join(data_structs ++ pair_structs, "\n\n")
  end

  # ---------------------------------------------------------------------
  # Expression & Statement Compiler
  # ---------------------------------------------------------------------

  # `tail` is `nil` or `%{name: fn_name, params: [{pvar, pty}], rem_idx: idx, ret_ty: ty}`.
  defp compile_expr({:ann, e, _ty}, env, exp, st, tail), do: compile_expr(e, env, exp, st, tail)

  defp compile_expr({:var, name}, env, exp, st, tail) do
    cond do
      Map.has_key?(env, name) ->
        case Map.fetch!(env, name) do
          {:val, expr, ty} ->
            {:ok, [], expr, ty, st}

          {:var_val, expr, ty} ->
            {:ok, [], expr, ty, st}

          {:ptr, expr, _root, ty} ->
            {:ok, [], "(*#{expr})", ty, st}

          {:ptr_ref, expr, _root, ty} ->
            {:ok, [], expr, ty, st}

          {:arena_field, base, off, ty} ->
            {expr, st} = emit_arena_load_expr(arena_addr(base, off), ty, st)
            {:ok, [], expr, ty, st}

          {:index, expr, ty} ->
            {:ok, [], expr, ty, st}
        end

      Map.has_key?(st.ctx.ctors, name) ->
        %{data: dname, index: idx} = Map.fetch!(st.ctx.ctors, name)

        with {:ok, dty} <- resolve_ty({:var, dname}, st.ctx) do
          st = register_type(dty, st)

          case dty do
            {:enum, _, _} -> {:ok, [], "#{idx}u", dty, st}
            {:struct, _, _, []} -> {:ok, [], "0u", dty, st}
            _ -> {:error, "under-applied constructor #{name}"}
          end
        end

      Map.has_key?(st.ctx.runs, name) ->
        compile_def_call(name, [], env, exp, st, tail)

      true ->
        {:error, "unbound variable #{name} in WGSL fragment"}
    end
  end

  defp compile_expr({:def, name}, env, exp, st, tail),
    do: compile_def_call(name, [], env, exp, st, tail)

  defp compile_expr(:ze, _env, _exp, st, _tail), do: {:ok, [], "0u", {:nat, 0}, st}
  defp compile_expr(:one, _env, _exp, st, _tail), do: {:ok, [], "0u", :unit, st}

  defp compile_expr({:nat, n}, _env, _exp, st, _tail) when is_integer(n) and n >= 0 do
    if n <= @u32_max do
      {:ok, [], "#{n}u", {:nat, n}, st}
    else
      {:error, {:nat_overflow, "Nat literal #{n} exceeds u32 in WGSL fragment"}}
    end
  end

  defp compile_expr({:su, inner}, env, _exp, st, _tail) do
    case nat_closed(inner) do
      {:ok, n} when n + 1 <= @u32_max ->
        {:ok, [], "#{n + 1}u", {:nat, n + 1}, st}

      {:ok, n} ->
        {:error, {:nat_overflow, "Nat literal #{n + 1} exceeds u32 in WGSL fragment"}}

      :error ->
        with {:ok, ls, ex, nty, st} <- compile_expr(inner, env, :nat, st, nil),
             true <- nat_ty?(nty) do
          b = nat_bound(nty)

          if b + 1 <= @u32_max do
            {:ok, ls, "(#{ex} + 1u)", {:nat, b + 1}, st}
          else
            {:error, {:nat_overflow, "unbounded Nat suc is outside the WGSL fragment"}}
          end
        else
          false -> {:error, "non-Nat operand to suc in WGSL fragment"}
          {:error, _} = err -> err
        end
    end
  end

  defp compile_expr({:word, true, []}, _env, _exp, st, _tail), do: {:ok, [], "true", :wbool, st}
  defp compile_expr({:word, false, []}, _env, _exp, st, _tail), do: {:ok, [], "false", :wbool, st}

  defp compile_expr({:word, {:lit, k, n}, []}, _env, _exp, st, _tail)
       when k in [:u8, :u32, :u64, :i64] do
    emit_word_lit(k, n, st)
  end

  defp compile_expr({:word, {:of, k}, [n]}, env, _exp, st, _tail)
       when k in [:u8, :u32, :u64, :i64] do
    case nat_closed(n) do
      {:ok, v} ->
        emit_word_lit(k, v, st)

      :error ->
        with {:ok, ls, ex, nty, st} <- compile_expr(n, env, :nat, st, nil),
             true <- nat_ty?(nty) do
          case k do
            :u8 -> {:ok, ls, "(#{ex} & 255u)", :u8, st}
            :u32 -> {:ok, ls, ex, :u32, st}
            k64 -> {:ok, ls, "MuroU64(#{ex}, 0u)", k64, %{st | used_u64: true}}
          end
        else
          false -> {:error, "non-Nat operand to word conversion in WGSL fragment"}
          {:error, _} = err -> err
        end
    end
  end

  defp compile_expr({:toi64, n}, env, exp, st, tail) do
    compile_expr({:word, {:of, :i64}, [n]}, env, exp, st, tail)
  end

  defp compile_expr({:word, :none, []}, _env, {:opt, k} = exp, st, _tail) do
    st = register_type(exp, st)

    if k in [:u64, :i64] do
      {:ok, [], "MuroOptU64(0u, MuroU64(0u, 0u))", exp, st}
    else
      {:ok, [], "MuroOptU32(0u, 0u)", exp, st}
    end
  end

  defp compile_expr({:word, :some, [x]}, env, exp, st, _tail) do
    inner_exp =
      case exp do
        {:opt, k} -> k
        _ -> nil
      end

    with {:ok, ls, ex, k, st} <- compile_expr(x, env, inner_exp, st, nil) do
      oty = {:opt, k}
      st = register_type(oty, st)

      if k in [:u64, :i64] do
        {:ok, ls, "MuroOptU64(1u, #{ex})", oty, st}
      else
        val = if k == :u8, do: "(#{ex} & 255u)", else: ex
        {:ok, ls, "MuroOptU32(1u, #{val})", oty, st}
      end
    end
  end

  defp compile_expr({:word, {:cast, dst}, [x]}, env, _exp, st, _tail)
       when dst in [:u8, :u32, :u64, :i64] do
    with {:ok, ls, ex, src, st} <- compile_expr(x, env, nil, st, nil) do
      emit_cast(src, dst, ls, ex, st)
    end
  end

  defp compile_expr({:word, :not, [x]}, env, exp, st, _tail) do
    with {:ok, ls, ex, k, st} <- compile_expr(x, env, exp, st, nil) do
      case k do
        :u8 ->
          {:ok, ls, "((~#{ex}) & 255u)", :u8, st}

        :u32 ->
          {:ok, ls, "(~#{ex})", :u32, st}

        k64 when k64 in [:u64, :i64] ->
          st = use_u64_op(st, :not)
          {:ok, ls, "muro_u64_not(#{ex})", k64, st}

        _ ->
          {:error, "unsupported noti operand"}
      end
    end
  end

  defp compile_expr({:word, op, [x, y]}, env, exp, st, _tail)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    with {:ok, l1, e1, k1, st} <- compile_expr(x, env, exp, st, nil),
         {:ok, l2, e2, k2, st} <- compile_expr(y, env, k1, st, nil),
         :ok <- check_type_compat(k1, k2) do
      emit_word_bin(op, k1, l1 ++ l2, e1, e2, st)
    end
  end

  defp compile_expr({:word, op, [x, y]}, env, _exp, st, _tail) when op in [:eq, :lt, :le] do
    with {:ok, l1, e1, k1, st} <- compile_expr(x, env, nil, st, nil),
         {:ok, l2, e2, k2, st} <- compile_expr(y, env, k1, st, nil),
         :ok <- check_type_compat(k1, k2) do
      emit_word_cmp(op, k1, l1 ++ l2, e1, e2, st)
    end
  end

  defp compile_expr({:word, op, [x, y]}, env, _exp, st, _tail) when op in [:div, :rem] do
    with {:ok, l1, e1, k1, st} <- compile_expr(x, env, nil, st, nil),
         {:ok, l2, e2, k2, st} <- compile_expr(y, env, k1, st, nil),
         :ok <- check_type_compat(k1, k2) do
      emit_word_divrem(op, k1, l1 ++ l2, e1, e2, st)
    end
  end

  defp compile_expr({:word, op, [x, amt]}, env, exp, st, _tail) when op in [:shl, :shr] do
    with {:ok, l1, e1, k, st} <- compile_expr(x, env, exp, st, nil) do
      case nat_closed(amt) do
        {:ok, c} ->
          emit_word_const_shift(op, k, l1, e1, c, st)

        :error ->
          with {:ok, l2, ea, aty, st} <- compile_expr(amt, env, :nat, st, nil),
               true <- nat_ty?(aty) do
            emit_word_shift(op, k, l1 ++ l2, e1, ea, st)
          else
            false -> {:error, "non-Nat shift amount in WGSL fragment"}
            {:error, _} = err -> err
          end
      end
    end
  end

  defp compile_expr({:f32, {:flit, bits}, []}, _env, _exp, st, _tail) when is_integer(bits) do
    hex = bits |> rem(0x1_0000_0000) |> Integer.to_string(16) |> String.pad_leading(8, "0")
    {:ok, [], "bitcast<f32>(0x#{hex}u)", :f32, st}
  end

  defp compile_expr({:f32, op, [x]}, env, _exp, st, _tail) when op in [:fneg, :frsqrt] do
    with {:ok, ls, ex, :f32, st} <- compile_expr(x, env, :f32, st, nil) do
      expr = if op == :fneg, do: "(-(#{ex}))", else: "inverseSqrt(#{ex})"
      {:ok, ls, expr, :f32, st}
    end
  end

  defp compile_expr({:f32, op, [x, y]}, env, _exp, st, _tail)
       when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle] do
    with {:ok, l1, e1, :f32, st} <- compile_expr(x, env, :f32, st, nil),
         {:ok, l2, e2, :f32, st} <- compile_expr(y, env, :f32, st, nil) do
      rty = if op in [:flt, :fle], do: :wbool, else: :f32

      expr =
        case op do
          :fadd -> "(#{e1} + #{e2})"
          :fsub -> "(#{e1} - #{e2})"
          :fmul -> "(#{e1} * #{e2})"
          :fdiv -> "(#{e1} / #{e2})"
          :fmin -> "min(#{e1}, #{e2})"
          :fmax -> "max(#{e1}, #{e2})"
          :flt -> "(#{e1} < #{e2})"
          :fle -> "(#{e1} <= #{e2})"
        end

      {:ok, l1 ++ l2, expr, rty, st}
    end
  end

  defp compile_expr({:pair, a, b}, env, exp, st, _tail) do
    {ea, eb} =
      case exp do
        {:pair, ta, tb} -> {ta, tb}
        _ -> {nil, nil}
      end

    with {:ok, l1, e1, ta, st} <- compile_expr(a, env, ea, st, nil),
         {:ok, l2, e2, tb, st} <- compile_expr(b, env, eb, st, nil) do
      ta_s = strip_nat_bound(ta)
      tb_s = strip_nat_bound(tb)
      pty = {:pair, ta_s, tb_s}
      st = register_type(pty, st)

      if arena_ty?(pty) do
        w = type_words(pty)
        {dst, st} = fresh_tmp("ar", st)
        st = arena_note_alloc(st, w)
        {s1, st} = emit_arena_store_lines(dst, e1, ta_s, st)
        {s2, st} = emit_arena_store_lines(arena_addr(dst, type_words(ta_s)), e2, tb_s, st)
        {:ok, l1 ++ l2 ++ ["let #{dst}: u32 = muro_a_alloc(#{w}u);"] ++ s1 ++ s2, dst, pty, st}
      else
        pname = wgsl_ty(pty, st)

        {:ok, l1 ++ l2, "#{pname}(#{to_store_expr(e1, ta_s)}, #{to_store_expr(e2, tb_s)})", pty,
         st}
      end
    end
  end

  defp compile_expr({:letp, scrut, a, b, body}, env, exp, st, tail) do
    with {:ok, ls, se, {:pair, ta, tb} = pty, st} <- compile_expr(scrut, env, nil, st, nil) do
      st = register_type(pty, st)

      if arena_ty?(pty) do
        {tmp, st} = fresh_tmp("p", st)

        env2 =
          env
          |> maybe_put_arena_field(a, tmp, 0, ta)
          |> maybe_put_arena_field(b, tmp, type_words(ta), tb)

        with {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
          {:ok, ls ++ ["let #{tmp}: u32 = #{se};"] ++ bl, be, rty, st}
        end
      else
        {tmp, st} = fresh_tmp("p", st)
        {va, st} = fresh_tmp(safe_ident(a), st)
        {vb, st} = fresh_tmp(safe_ident(b), st)

        bind_lines = [
          "let #{tmp} = #{se};",
          "let #{va}: #{val_wgsl_ty(ta, st)} = #{from_store_expr("#{tmp}.fst", ta)};",
          "let #{vb}: #{val_wgsl_ty(tb, st)} = #{from_store_expr("#{tmp}.snd", tb)};"
        ]

        env2 = env |> Map.put(a, {:val, va, ta}) |> Map.put(b, {:val, vb, tb})

        with {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
          {:ok, ls ++ bind_lines ++ bl, be, rty, st}
        end
      end
    end
  end

  defp compile_expr({:mwbool, scrut, _mv, _mot, branches}, env, exp, st, tail) do
    with {:ok, sl, se, :wbool, st} <- compile_expr(scrut, env, :wbool, st, nil),
         {_, [], tbody} <-
           Enum.find(branches, fn {c, _, _} -> c == "wtrue" end) || {:error, "missing wtrue"},
         {_, [], fbody} <-
           Enum.find(branches, fn {c, _, _} -> c == "wfalse" end) || {:error, "missing wfalse"} do
      compile_if_else(sl, se, tbody, fbody, env, exp, st, tail)
    end
  end

  defp compile_expr({:mopt, scrut, _mv, _mot, branches}, env, exp, st, tail) do
    with {:ok, sl, se, {:opt, k}, st} <- compile_expr(scrut, env, nil, st, nil),
         {_, [vname], sbody} <-
           Enum.find(branches, fn {c, _, _} -> c == "wsome" end) || {:error, "missing wsome"},
         {_, [], nbody} <-
           Enum.find(branches, fn {c, _, _} -> c == "wnone" end) || {:error, "missing wnone"} do
      {otmp, st} = fresh_tmp("opt", st)
      {vvar, st} = fresh_tmp(safe_ident(vname), st)
      setup = sl ++ ["let #{otmp} = #{se};"]
      env_some = Map.put(env, vname, {:val, vvar, k})
      some_pre = ["let #{vvar}: #{val_wgsl_ty(k, st)} = #{from_store_expr("#{otmp}.val", k)};"]

      compile_if_else_pre(
        setup,
        "(#{otmp}.tag != 0u)",
        some_pre,
        sbody,
        env_some,
        [],
        nbody,
        env,
        exp,
        st,
        tail
      )
    end
  end

  defp compile_expr({:mnat, scrut, _mv, _mot, zbody, pred_name, sbody}, env, exp, st, tail) do
    with {:ok, sl, se, sty, st} <- compile_expr(scrut, env, :nat, st, nil),
         true <- nat_ty?(sty) do
      # WGSL `break` inside `switch` exits the `switch`, not an enclosing `loop`,
      # so tail-position `mnat` chains inside a loop lower to `if/else` instead.
      skip_switch? = is_map(tail)

      case if(skip_switch?, do: :no, else: collect_mnat_chain(zbody, pred_name, sbody, 0, [])) do
        {:ok, cases, default_body} ->
          {ntmp, st} = fresh_tmp("nat", st)
          setup = sl ++ ["let #{ntmp}: u32 = #{se};"]
          compile_mnat_switch(setup, ntmp, cases, default_body, env, exp, st, tail)

        :no ->
          sb = nat_bound(sty)
          pred_b = max(sb - 1, 0)
          {ntmp, st} = fresh_tmp("nat", st)
          {pvar, st} = fresh_tmp(safe_ident(pred_name), st)
          setup = sl ++ ["let #{ntmp}: u32 = #{se};"]
          suc_pre = ["let #{pvar}: u32 = (#{ntmp} - 1u);"]

          # Track pred_var binding when scrutinizing the loop's rem parameter, and tighten
          # step-by-1 counter bounds inside the rem >= 1 branch (c + rem <= B_c + B_rem => c <= B_c + B_rem - 1).
          {tail_suc, env_suc_base} =
            case tail do
              %{rem_var: rvar, step_counters: sc} when se == rvar ->
                tightened =
                  Enum.reduce(sc, env, fn {cname, {c_var, c_suc_bound}}, eacc ->
                    case Map.get(eacc, cname) do
                      {:val, ^c_var, _} ->
                        Map.put(eacc, cname, {:val, c_var, {:nat, c_suc_bound}})

                      _ ->
                        eacc
                    end
                  end)

                {Map.put(tail, :pred_var, pvar), tightened}

              other ->
                {other, env}
            end

          env_suc = Map.put(env_suc_base, pred_name, {:val, pvar, {:nat, pred_b}})

          compile_if_else_pre(
            setup,
            "(#{ntmp} == 0u)",
            [],
            zbody,
            env,
            suc_pre,
            sbody,
            env_suc,
            exp,
            st,
            tail,
            tail_suc
          )
      end
    else
      false -> {:error, "non-Nat match scrutinee in WGSL fragment"}
      {:error, _} = err -> err
    end
  end

  defp compile_expr({:munit, scrut, _mv, _mot, ubody}, env, exp, st, tail) do
    with {:ok, sl, _se, :unit, st} <- compile_expr(scrut, env, :unit, st, nil),
         {:ok, ul, ue, rty, st} <- compile_expr(ubody, env, exp, st, tail) do
      {:ok, sl ++ ul, ue, rty, st}
    end
  end

  defp compile_expr({:mdata, scrut, _mv, _mot, branches}, env, exp, st, tail) do
    case direct_struct_ref(scrut, env) do
      {:ok, ref_kind, ref_expr, root_id, {:struct, _name, cname, fields}} ->
        case Enum.find(branches, fn {c, _, _} -> c == cname end) do
          {_, binders, body} ->
            %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)
            live_mask = ctor_live_mask(ctor)

            with {:ok, bind_lines, env2, st} <-
                   bind_struct_fields_ref(
                     ref_kind,
                     ref_expr,
                     root_id,
                     binders,
                     live_mask,
                     fields,
                     body,
                     env,
                     st
                   ),
                 {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
              {:ok, bind_lines ++ bl, be, rty, st}
            end

          nil ->
            {:error, "missing branch for #{cname}"}
        end

      :none ->
        with {:ok, sl, se, sty, st} <- compile_expr(scrut, env, nil, st, nil) do
          case sty do
            {:struct, _name, cname, fields} ->
              case Enum.find(branches, fn {c, _, _} -> c == cname end) do
                {_, binders, body} ->
                  %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)
                  live_mask = ctor_live_mask(ctor)

                  cond do
                    arena_ty?(sty) ->
                      {dtmp, decl_lines, st} =
                        if Regex.match?(~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, se) do
                          {se, [], st}
                        else
                          {v, st} = fresh_tmp("d", st)
                          {v, ["let #{v}: u32 = #{se};"], st}
                        end

                      compile_arena_mdata(
                        sl ++ decl_lines,
                        dtmp,
                        sty,
                        cname,
                        binders,
                        live_mask,
                        fields,
                        body,
                        env,
                        exp,
                        st,
                        tail
                      )

                    large_struct_ty?(sty) ->
                      {dtmp, st} = fresh_tmp("d", st)
                      st = register_type(sty, st)
                      decl = "var #{dtmp}: #{wgsl_ty(sty, st)} = #{se};"

                      with {:ok, bind_lines, env2, st} <-
                             bind_struct_fields_ref(
                               :var_val,
                               dtmp,
                               dtmp,
                               binders,
                               live_mask,
                               fields,
                               body,
                               env,
                               st
                             ),
                           {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
                        {:ok, sl ++ [decl] ++ bind_lines ++ bl, be, rty, st}
                      end

                    true ->
                      {dtmp, st} = fresh_tmp("d", st)

                      with {:ok, bind_lines, env2, st} <-
                             bind_struct_fields(dtmp, binders, live_mask, fields, body, env, st),
                           {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
                        {:ok, sl ++ ["let #{dtmp} = #{se};"] ++ bind_lines ++ bl, be, rty, st}
                      end
                  end

                nil ->
                  {:error, "missing branch for #{cname}"}
              end

            {:enum, _name, ctors} ->
              {etmp, st} = fresh_tmp("e", st)
              indexed = Enum.with_index(ctors)

              compile_enum_chain(
                sl ++ ["let #{etmp}: u32 = #{se};"],
                etmp,
                indexed,
                branches,
                env,
                exp,
                st,
                tail
              )

            _ ->
              {:error, "unsupported match scrutinee in WGSL fragment"}
          end
        end
    end
  end

  defp compile_expr({:app, _, _} = app, env, exp, st, tail) do
    case collect_apps(app, []) do
      {{:lam, _, _, _, _} = lam, args} ->
        compile_applied_lams(lam, args, env, exp, st, tail)

      {{:var, name}, args} ->
        if Map.has_key?(env, name) do
          {:error, "higher-order application is outside the WGSL fragment"}
        else
          compile_named_app(name, args, env, exp, st, tail)
        end

      {{:def, name}, args} ->
        compile_named_app(name, args, env, exp, st, tail)

      _ ->
        {:error, "higher-order application is outside the WGSL fragment"}
    end
  end

  defp compile_expr(_, _env, _exp, _st, _tail),
    do: {:error, "non-scalar body is outside the U32 fragment"}

  defp compile_named_app("fin32", [_n, i], env, _exp, st, _tail) do
    case i do
      {:var, name} ->
        case Map.get(env, name) do
          {:index, ex, :u32} -> {:ok, [], ex, :u32, st}
          _ -> {:error, "unsupported fin32 in WGSL fragment"}
        end

      _ ->
        {:error, "unsupported fin32 in WGSL fragment"}
    end
  end

  defp compile_named_app("fst", [arg], env, _exp, st, _tail) do
    with {:ok, ls, ex, {:pair, ta, _tb} = pty, st} <- compile_expr(arg, env, nil, st, nil) do
      if arena_ty?(pty) do
        {val_expr, st} = emit_arena_load_expr(ex, ta, st)
        {:ok, ls, val_expr, ta, st}
      else
        {:ok, ls, from_store_expr("(#{ex}).fst", ta), ta, st}
      end
    end
  end

  defp compile_named_app("snd", [arg], env, _exp, st, _tail) do
    with {:ok, ls, ex, {:pair, ta, tb} = pty, st} <- compile_expr(arg, env, nil, st, nil) do
      if arena_ty?(pty) do
        {val_expr, st} = emit_arena_load_expr(arena_addr(ex, type_words(ta)), tb, st)
        {:ok, ls, val_expr, tb, st}
      else
        {:ok, ls, from_store_expr("(#{ex}).snd", tb), tb, st}
      end
    end
  end

  defp compile_named_app(name, args, env, exp, st, tail) do
    case Map.fetch(st.ctx.nat_prims, name) do
      {:ok, op} ->
        compile_nat_prim(op, args, env, st)

      :error ->
        cond do
          Map.has_key?(st.ctx.ctors, name) ->
            compile_ctor_app(name, args, env, st)

          Map.has_key?(st.ctx.runs, name) ->
            compile_def_call(name, args, env, exp, st, tail)

          true ->
            {:error, "unknown call #{name} in WGSL fragment"}
        end
    end
  end

  defp compile_nat_prim(:pred, [arg], env, st) do
    with {:ok, ls, ex, nty, st} <- compile_expr(arg, env, :nat, st, nil),
         true <- nat_ty?(nty) do
      b = max(nat_bound(nty) - 1, 0)
      {:ok, ls, "select((#{ex} - 1u), 0u, (#{ex} == 0u))", {:nat, b}, st}
    else
      false -> {:error, "non-Nat operand to pred in WGSL fragment"}
      {:error, _} = err -> err
    end
  end

  defp compile_nat_prim(:minus, [a, b], env, st) do
    with {:ok, l1, e1, t1, st} <- compile_expr(a, env, :nat, st, nil),
         true <- nat_ty?(t1),
         {:ok, l2, e2, t2, st} <- compile_expr(b, env, :nat, st, nil),
         true <- nat_ty?(t2) do
      ba = nat_bound(t1)
      {:ok, l1 ++ l2, "select((#{e1} - #{e2}), 0u, (#{e1} <= #{e2}))", {:nat, ba}, st}
    else
      false -> {:error, "non-Nat operand to minus in WGSL fragment"}
      {:error, _} = err -> err
    end
  end

  defp compile_nat_prim(:plus, [a, b], env, st) do
    with {:ok, l1, e1, t1, st} <- compile_expr(a, env, :nat, st, nil),
         true <- nat_ty?(t1),
         {:ok, l2, e2, t2, st} <- compile_expr(b, env, :nat, st, nil),
         true <- nat_ty?(t2) do
      sum_bound = nat_bound(t1) + nat_bound(t2)

      if sum_bound <= @u32_max do
        {:ok, l1 ++ l2, "(#{e1} + #{e2})", {:nat, sum_bound}, st}
      else
        {:error, {:nat_overflow, "unbounded Nat plus is outside the WGSL fragment"}}
      end
    else
      false -> {:error, "non-Nat operand to plus in WGSL fragment"}
      {:error, _} = err -> err
    end
  end

  defp compile_nat_prim(:times, [a, b], env, st) do
    with {:ok, l1, e1, t1, st} <- compile_expr(a, env, :nat, st, nil),
         true <- nat_ty?(t1),
         {:ok, l2, e2, t2, st} <- compile_expr(b, env, :nat, st, nil),
         true <- nat_ty?(t2) do
      prod_bound = nat_bound(t1) * nat_bound(t2)

      if prod_bound <= @u32_max do
        {:ok, l1 ++ l2, "(#{e1} * #{e2})", {:nat, prod_bound}, st}
      else
        {:error, {:nat_overflow, "unbounded Nat times is outside the WGSL fragment"}}
      end
    else
      false -> {:error, "non-Nat operand to times in WGSL fragment"}
      {:error, _} = err -> err
    end
  end

  defp compile_nat_prim(op, _args, _env, _st),
    do: {:error, "unsupported arity for Nat primitive #{op} in WGSL fragment"}

  defp direct_struct_ref({:ann, e, _}, env), do: direct_struct_ref(e, env)

  defp direct_struct_ref({:var, vname}, env) do
    case Map.get(env, vname) do
      {:ptr, expr, root, {:struct, _, _, [_ | _]} = ty} -> {:ok, :ptr, expr, root, ty}
      {:ptr_ref, expr, root, {:struct, _, _, [_ | _]} = ty} -> {:ok, :ptr_ref, expr, root, ty}
      {:var_val, expr, {:struct, _, _, [_ | _]} = ty} -> {:ok, :var_val, expr, expr, ty}
      _ -> :none
    end
  end

  defp direct_struct_ref(_, _env), do: :none

  defp ctor_live_mask(ctor) do
    ctor.type |> pi_qtys() |> Enum.map(&(not erased_qty?(&1)))
  end

  defp extract_live_binders(binders, live_mask, fields) do
    cond do
      length(binders) == length(live_mask) ->
        live = filter_live(binders, live_mask)

        if length(live) == length(fields),
          do: {:ok, live},
          else: {:error, "constructor pattern arity mismatch"}

      length(binders) == length(fields) and Enum.all?(live_mask, & &1) ->
        {:ok, binders}

      true ->
        {:error, "constructor pattern arity mismatch"}
    end
  end

  defp bind_struct_fields_ref(
         ref_kind,
         ref_expr,
         root_id,
         binders,
         live_mask,
         fields,
         body,
         env,
         st
       ) do
    with {:ok, live_binders} <- extract_live_binders(binders, live_mask, fields) do
      base = if ref_kind == :ptr, do: "(*#{ref_expr})", else: ref_expr

      {lines, env2, st2} =
        live_binders
        |> Enum.zip(fields)
        |> Enum.with_index()
        |> Enum.reduce({[], env, st}, fn {{bname, {_fname, fty}}, i}, {lines, env_acc, st_acc} ->
          if bname == "_" or not mentions_var?(bname, body) do
            {lines, env_acc, st_acc}
          else
            st_acc = register_type(fty, st_acc)

            cond do
              large_struct_ty?(fty) and ref_kind in [:ptr, :ptr_ref] ->
                # Immutable pointer parameter: project lazily without copying every field.
                {lines, Map.put(env_acc, bname, {:ptr_ref, "#{base}.f#{i}", root_id, fty}),
                 st_acc}

              large_struct_ty?(fty) ->
                {v, st_acc} = fresh_tmp(safe_ident(bname), st_acc)
                line = "var #{v}: #{wgsl_ty(fty, st_acc)} = #{base}.f#{i};"
                {lines ++ [line], Map.put(env_acc, bname, {:var_val, v, fty}), st_acc}

              true ->
                {v, st_acc} = fresh_tmp(safe_ident(bname), st_acc)

                line =
                  "let #{v}: #{wgsl_ty(fty, st_acc)} = #{from_store_expr("#{base}.f#{i}", fty)};"

                {lines ++ [line], Map.put(env_acc, bname, {:val, v, fty}), st_acc}
            end
          end
        end)

      {:ok, lines, env2, st2}
    end
  end

  defp bind_struct_fields(dtmp, binders, live_mask, fields, body, env, st) do
    with {:ok, live_binders} <- extract_live_binders(binders, live_mask, fields) do
      {lines, env2, st2} =
        live_binders
        |> Enum.zip(fields)
        |> Enum.with_index()
        |> Enum.reduce({[], env, st}, fn {{bname, {_fname, fty}}, i}, {lines, env_acc, st_acc} ->
          if bname == "_" or not mentions_var?(bname, body) do
            {lines, env_acc, st_acc}
          else
            st_acc = register_type(fty, st_acc)
            {v, st_acc} = fresh_tmp(safe_ident(bname), st_acc)

            if large_struct_ty?(fty) do
              line = "var #{v}: #{wgsl_ty(fty, st_acc)} = #{dtmp}.f#{i};"
              {lines ++ [line], Map.put(env_acc, bname, {:var_val, v, fty}), st_acc}
            else
              line =
                "let #{v}: #{wgsl_ty(fty, st_acc)} = #{from_store_expr("#{dtmp}.f#{i}", fty)};"

              {lines ++ [line], Map.put(env_acc, bname, {:val, v, fty}), st_acc}
            end
          end
        end)

      {:ok, lines, env2, st2}
    end
  end

  defp maybe_put_arena_field(env, "_", _base, _off, _ty), do: env

  defp maybe_put_arena_field(env, name, base, off, ty),
    do: Map.put(env, name, {:arena_field, base, off, ty})

  defp compile_arena_mdata(
         setup,
         dtmp,
         sty,
         cname,
         binders,
         live_mask,
         fields,
         body,
         env,
         exp,
         st,
         tail
       ) do
    with {:ok, live_binders} <- extract_live_binders(binders, live_mask, fields) do
      offsets = struct_field_offsets(fields)

      binder_info =
        Enum.zip(live_binders, offsets)
        |> Enum.reduce(%{}, fn {bname, {idx, _fn, fty, off}}, acc ->
          if bname == "_", do: acc, else: Map.put(acc, bname, {idx, fty, off})
        end)

      env_fields =
        Enum.zip(live_binders, offsets)
        |> Enum.reduce(env, fn {bname, {_idx, _fn, fty, off}}, acc ->
          if bname == "_" or not mentions_var?(bname, body) do
            acc
          else
            Map.put(acc, bname, {:arena_field, dtmp, off, fty})
          end
        end)

      case try_arena_field_select_switch(setup, dtmp, binder_info, body, env_fields, st) do
        {:ok, lines, res_expr, fty, st2} ->
          {:ok, lines, res_expr, fty, st2}

        :no ->
          case try_arena_struct_update_switch(
                 setup,
                 dtmp,
                 sty,
                 cname,
                 live_binders,
                 offsets,
                 body,
                 env,
                 st
               ) do
            {:ok, lines, res_expr, rty, st2} ->
              {:ok, lines, res_expr, rty, st2}

            :no ->
              with {:ok, bl, be, rty, st2} <- compile_expr(body, env_fields, exp, st, tail) do
                {:ok, setup ++ bl, be, rty, st2}
              end
          end
      end
    end
  end

  defp arena_offset_lines_and_expr(ie, cases, case_offs, def_off, st) do
    case linear_offset_stride(cases, case_offs, def_off) do
      {:ok, max_idx, 1} ->
        {[], "min(#{ie}, #{max_idx}u)", st}

      {:ok, max_idx, stride} ->
        {[], "(min(#{ie}, #{max_idx}u) * #{stride}u)", st}

      :no ->
        {off_var, st} = fresh_tmp("off", st)

        sw_lines =
          Enum.zip(cases, case_offs)
          |> Enum.map(fn {{k, _}, off} -> "    case #{k}u: { #{off_var} = #{off}u; }" end)

        lines =
          ["var #{off_var}: u32;", "switch (#{ie}) {"] ++
            sw_lines ++
            ["    default: { #{off_var} = #{def_off}u; }", "}"]

        {lines, off_var, st}
    end
  end

  defp linear_offset_stride(cases, case_offs, def_off) do
    n = length(cases)

    if n >= 1 and List.first(case_offs) == 0 do
      stride =
        if n >= 2,
          do: Enum.at(case_offs, 1),
          else: def_off

      if stride > 0 and def_off == n * stride and
           Enum.all?(Enum.zip(cases, case_offs), fn {{k, _}, off} -> off == k * stride end) do
        {:ok, n, stride}
      else
        :no
      end
    else
      :no
    end
  end

  defp try_arena_field_select_switch(setup, dtmp, binder_info, body, env, st) do
    case unwrap_ann(body) do
      {:mnat, idx_scrut, _mv, _mot, zbody, pred_name, sbody} ->
        case collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
          {:ok, cases, default_body} ->
            all_arms = Enum.map(cases, &elem(&1, 1)) ++ [default_body]

            matched =
              Enum.reduce_while(all_arms, {:ok, [], nil}, fn arm_body, {:ok, acc, fty_acc} ->
                case unwrap_ann(arm_body) do
                  {:var, bname} ->
                    case Map.get(binder_info, bname) do
                      {_idx, fty, off} ->
                        if fty_acc == nil or fty_acc == fty do
                          {:cont, {:ok, acc ++ [off], fty}}
                        else
                          {:halt, :no}
                        end

                      nil ->
                        {:halt, :no}
                    end

                  _ ->
                    {:halt, :no}
                end
              end)

            case matched do
              {:ok, arm_offs, fty} when fty != nil ->
                with {:ok, il, ie, ity, st} <- compile_expr(idx_scrut, env, :nat, st, nil),
                     true <- nat_ty?(ity) do
                  st = register_type(fty, st)
                  {case_offs, [def_off]} = Enum.split(arm_offs, length(cases))

                  {off_lines, off_expr, st} =
                    arena_offset_lines_and_expr(ie, cases, case_offs, def_off, st)

                  lines = setup ++ il ++ off_lines
                  {res_expr, st} = emit_arena_load_expr("(#{dtmp} + #{off_expr})", fty, st)
                  {:ok, lines, res_expr, fty, st}
                else
                  _ -> :no
                end

              _ ->
                :no
            end

          :no ->
            :no
        end

      _ ->
        :no
    end
  end

  defp try_arena_struct_update_switch(
         setup,
         dtmp,
         sty,
         cname,
         live_binders,
         offsets,
         body,
         outer_env,
         st
       ) do
    case unwrap_ann(body) do
      {:mnat, idx_scrut, _mv, _mot, zbody, pred_name, sbody} ->
        case collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
          {:ok, cases, default_body} ->
            %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)
            qtys = pi_qtys(ctor.type)
            binder_set = MapSet.new(Enum.reject(live_binders, &(&1 == "_")))
            all_arms = Enum.map(cases, &elem(&1, 1)) ++ [default_body]

            matched =
              Enum.reduce_while(all_arms, {:ok, [], nil, nil}, fn arm_body,
                                                                  {:ok, acc, fty_acc, val_acc} ->
                case extract_single_field_update(arm_body, cname, qtys, live_binders, offsets) do
                  {:ok, fty, off, val_ast} ->
                    val_u = unwrap_ann(val_ast)

                    if (fty_acc == nil or fty_acc == fty) and
                         (val_acc == nil or val_acc == val_u) and
                         not Enum.any?(binder_set, &mentions_var?(&1, val_u)) do
                      {:cont, {:ok, acc ++ [off], fty, val_u}}
                    else
                      {:halt, :no}
                    end

                  :no ->
                    {:halt, :no}
                end
              end)

            case matched do
              {:ok, arm_offs, fty, val_ast} when fty != nil and val_ast != nil ->
                with {:ok, il, ie, ity, st} <- compile_expr(idx_scrut, outer_env, :nat, st, nil),
                     true <- nat_ty?(ity),
                     {:ok, vl, ve, vty, st} <- compile_expr(val_ast, outer_env, fty, st, nil),
                     :ok <- check_type_compat(vty, fty) do
                  st = register_type(sty, st)
                  st = register_type(fty, st)
                  w = type_words(sty)
                  {dst, st} = fresh_tmp("ar", st)
                  st = arena_note_alloc(st, w)
                  {case_offs, [def_off]} = Enum.split(arm_offs, length(cases))

                  {off_lines, off_expr, st} =
                    arena_offset_lines_and_expr(ie, cases, case_offs, def_off, st)

                  {store_lines, st} =
                    emit_arena_store_lines("(#{dst} + #{off_expr})", ve, fty, st)

                  lines =
                    setup ++
                      il ++
                      vl ++
                      [
                        "let #{dst}: u32 = muro_a_alloc(#{w}u);",
                        "muro_a_copy(#{dst}, #{dtmp}, #{w}u);"
                      ] ++
                      off_lines ++
                      store_lines

                  {:ok, lines, dst, sty, st}
                else
                  _ -> :no
                end

              _ ->
                :no
            end

          :no ->
            :no
        end

      _ ->
        :no
    end
  end

  defp detect_arena_get_fn(name, st) do
    with {:ok, sig} <- fn_sig(name, st),
         {:mdata, scrut, _mv, _mot, [{cname, binders, mbody}]} <- unwrap_ann(sig.body),
         {:var, tname} <- unwrap_ann(scrut),
         t_idx when is_integer(t_idx) <-
           Enum.find_index(sig.params, fn {pn, pty} -> pn == tname and arena_ty?(pty) end),
         {_pn, {:struct, _dn, ^cname, fields} = sty} <- Enum.at(sig.params, t_idx),
         %{ctor: ctor} <- Map.get(st.ctx.ctors, cname),
         {:ok, live_binders} <- extract_live_binders(binders, ctor_live_mask(ctor), fields),
         {:mnat, idx_scrut, _mv2, _mot2, zbody, pred_name, sbody} <- unwrap_ann(mbody),
         {:var, iname} <- unwrap_ann(idx_scrut),
         i_idx when is_integer(i_idx) <-
           Enum.find_index(sig.params, fn {pn, pty} -> pn == iname and pty == :nat end),
         true <- i_idx != t_idx,
         {:ok, cases, default_body} <- collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
      offsets = struct_field_offsets(fields)

      binder_info =
        Enum.zip(live_binders, offsets)
        |> Enum.reduce(%{}, fn {bname, {idx, _fn, fty, off}}, acc ->
          if bname == "_", do: acc, else: Map.put(acc, bname, {idx, fty, off})
        end)

      all_arms = Enum.map(cases, &elem(&1, 1)) ++ [default_body]

      matched =
        Enum.reduce_while(all_arms, {:ok, [], nil}, fn arm_body, {:ok, acc, fty_acc} ->
          case unwrap_ann(arm_body) do
            {:var, bname} ->
              case Map.get(binder_info, bname) do
                {_idx, fty, off} when fty_acc == nil or fty_acc == fty ->
                  {:cont, {:ok, acc ++ [off], fty}}

                _ ->
                  {:halt, :no}
              end

            _ ->
              {:halt, :no}
          end
        end)

      case matched do
        {:ok, arm_offs, fty} when fty == sig.ret_ty ->
          {case_offs, [def_off]} = Enum.split(arm_offs, length(cases))

          {:ok,
           %{
             live_mask: sig.live_mask,
             arity: length(sig.params),
             t_idx: t_idx,
             i_idx: i_idx,
             struct_ty: sty,
             elem_ty: fty,
             cases: cases,
             case_offs: case_offs,
             def_off: def_off
           }}

        _ ->
          :no
      end
    else
      _ -> :no
    end
  end

  defp detect_ctor_wrapper(name, st) do
    with {:ok, sig} <- fn_sig(name, st),
         {{hk, cname}, raw_args} when hk in [:var, :def] <- collect_apps(unwrap_ann(sig.body), []),
         false <- hk == :var and MapSet.member?(sig.all_param_names, cname),
         %{ctor: ctor} <- Map.get(st.ctx.ctors, cname),
         qtys <- pi_qtys(ctor.type),
         true <- length(raw_args) == length(qtys),
         live_args <- filter_live(raw_args, Enum.map(qtys, &(not erased_qty?(&1)))),
         true <- length(live_args) == length(sig.params),
         true <-
           Enum.zip(live_args, sig.params)
           |> Enum.all?(fn {arg, {pn, _pty}} -> unwrap_ann(arg) == {:var, pn} end) do
      {:ok, cname, sig.live_mask}
    else
      _ -> :no
    end
  end

  defp detect_arena_update_fn(name, st) do
    with {:ok, sig} <- fn_sig(name, st),
         true <- arena_ty?(sig.ret_ty),
         {:mdata, scrut, _mv, _mot, [{cname, binders, mbody}]} <- unwrap_ann(sig.body),
         {:var, tname} <- unwrap_ann(scrut),
         t_idx when is_integer(t_idx) <-
           Enum.find_index(sig.params, fn {pn, pty} -> pn == tname and pty == sig.ret_ty end),
         {:struct, _dn, ^cname, fields} <- sig.ret_ty,
         %{ctor: ctor} <- Map.get(st.ctx.ctors, cname),
         {:ok, live_binders} <- extract_live_binders(binders, ctor_live_mask(ctor), fields),
         {:mnat, idx_scrut, _mv2, _mot2, zbody, pred_name, sbody} <- unwrap_ann(mbody),
         {:var, iname} <- unwrap_ann(idx_scrut),
         i_idx when is_integer(i_idx) <-
           Enum.find_index(sig.params, fn {pn, pty} -> pn == iname and pty == :nat end),
         true <- i_idx != t_idx,
         {:ok, cases, default_body} <- collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
      offsets = struct_field_offsets(fields)
      qtys = pi_qtys(ctor.type)
      binder_set = MapSet.new(Enum.reject(live_binders, &(&1 == "_")))
      all_arms = Enum.map(cases, &elem(&1, 1)) ++ [default_body]

      matched =
        Enum.reduce_while(all_arms, {:ok, [], nil, nil}, fn arm_body,
                                                            {:ok, acc, fty_acc, val_acc} ->
          case extract_single_field_update(arm_body, cname, qtys, live_binders, offsets) do
            {:ok, fty, off, val_ast} ->
              val_u = unwrap_ann(val_ast)

              if (fty_acc == nil or fty_acc == fty) and
                   (val_acc == nil or val_acc == val_u) and
                   not Enum.any?(binder_set, &mentions_var?(&1, val_u)) do
                {:cont, {:ok, acc ++ [off], fty, val_u}}
              else
                {:halt, :no}
              end

            :no ->
              {:halt, :no}
          end
        end)

      case matched do
        {:ok, arm_offs, fty, {:var, vname}} when fty != nil ->
          case Enum.find_index(sig.params, fn {pn, pty} -> pn == vname and pty == fty end) do
            v_idx when is_integer(v_idx) and v_idx != t_idx and v_idx != i_idx ->
              {case_offs, [def_off]} = Enum.split(arm_offs, length(cases))

              {:ok,
               %{
                 live_mask: sig.live_mask,
                 arity: length(sig.params),
                 t_idx: t_idx,
                 i_idx: i_idx,
                 v_idx: v_idx,
                 struct_ty: sig.ret_ty,
                 elem_ty: fty,
                 cases: cases,
                 case_offs: case_offs,
                 def_off: def_off
               }}

            _ ->
              :no
          end

        _ ->
          :no
      end
    else
      _ -> :no
    end
  end

  defp all_zero_const?(term, env, st, seen) do
    case unwrap_ann(term) do
      :ze ->
        true

      :one ->
        true

      {:nat, 0} ->
        true

      {:word, false, []} ->
        true

      {:word, {:lit, _, 0}, []} ->
        true

      {:word, {:of, _}, [arg]} ->
        nat_closed(arg) == {:ok, 0}

      {:toi64, arg} ->
        nat_closed(arg) == {:ok, 0}

      {:var, name} ->
        cond do
          Map.has_key?(env, name) ->
            false

          Map.has_key?(st.ctx.ctors, name) ->
            %{index: idx} = Map.fetch!(st.ctx.ctors, name)
            idx == 0

          Map.has_key?(st.ctx.runs, name) and not MapSet.member?(seen, name) ->
            defn = Map.fetch!(st.ctx.runs, name)
            {lparams, body} = lams(defn.body)
            {pparams, _} = pis(defn.type)

            if length(lparams) == length(pparams) and
                 Enum.all?(pparams, fn {q, _, _} -> erased_qty?(q) end) do
              all_zero_const?(body, %{}, st, MapSet.put(seen, name))
            else
              false
            end

          true ->
            false
        end

      {:def, name} ->
        if Map.has_key?(st.ctx.runs, name) and not MapSet.member?(seen, name) do
          defn = Map.fetch!(st.ctx.runs, name)
          {lparams, body} = lams(defn.body)
          {pparams, _} = pis(defn.type)

          if length(lparams) == length(pparams) and
               Enum.all?(pparams, fn {q, _, _} -> erased_qty?(q) end) do
            all_zero_const?(body, %{}, st, MapSet.put(seen, name))
          else
            false
          end
        else
          false
        end

      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{hk, cname}, args} when hk in [:var, :def] ->
            cond do
              hk == :var and Map.has_key?(env, cname) ->
                false

              Map.has_key?(st.ctx.ctors, cname) ->
                %{ctor: ctor, index: idx} = Map.fetch!(st.ctx.ctors, cname)
                qtys = pi_qtys(ctor.type)

                if idx == 0 and length(args) == length(qtys) do
                  live_args = filter_live(args, Enum.map(qtys, &(not erased_qty?(&1))))
                  Enum.all?(live_args, &all_zero_const?(&1, env, st, seen))
                else
                  false
                end

              Map.has_key?(st.ctx.runs, cname) and not MapSet.member?(seen, cname) ->
                # Recognize trivial zero-const wrappers like mkEpConW / mkLimitConW applied to all-zero args.
                defn = Map.fetch!(st.ctx.runs, cname)
                {lparams, body} = lams(defn.body)
                {pparams, _} = pis(defn.type)

                if length(lparams) == length(pparams) and length(args) == length(lparams) do
                  live_mask = Enum.map(pparams, fn {q, _, _} -> not erased_qty?(q) end)
                  live_args = filter_live(args, live_mask)
                  live_names = lparams |> filter_live(live_mask) |> Enum.map(&elem(&1, 2))

                  if Enum.all?(live_args, &all_zero_const?(&1, env, st, seen)) do
                    # Check if body is directly a zero-const constructor of those params
                    case collect_apps(unwrap_ann(body), []) do
                      {{chk, c2}, cargs} when chk in [:var, :def] ->
                        case Map.get(st.ctx.ctors, c2) do
                          %{ctor: ctor2, index: 0} ->
                            cqtys = pi_qtys(ctor2.type)

                            if length(cargs) == length(cqtys) do
                              clive = filter_live(cargs, Enum.map(cqtys, &(not erased_qty?(&1))))
                              pset = MapSet.new(live_names)

                              Enum.all?(clive, fn ca ->
                                case unwrap_ann(ca) do
                                  {:var, vn} -> MapSet.member?(pset, vn)
                                  _ -> all_zero_const?(ca, %{}, st, MapSet.put(seen, cname))
                                end
                              end)
                            else
                              false
                            end

                          _ ->
                            false
                        end

                      _ ->
                        false
                    end
                  else
                    false
                  end
                else
                  false
                end

              true ->
                false
            end

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp extract_single_field_update(arm_body, cname, qtys, live_binders, offsets) do
    case collect_apps(unwrap_ann(arm_body), []) do
      {{head_kind, ^cname}, args} when head_kind in [:var, :def] ->
        live_args =
          args
          |> Enum.zip(qtys)
          |> Enum.flat_map(fn {a, q} -> if erased_qty?(q), do: [], else: [a] end)

        if length(live_args) == length(live_binders) do
          diffs =
            Enum.zip([live_args, live_binders, offsets])
            |> Enum.flat_map(fn {arg, bname, {_idx, _fn, fty, off}} ->
              case unwrap_ann(arg) do
                {:var, ^bname} when bname != "_" -> []
                _ -> [{fty, off, arg}]
              end
            end)

          case diffs do
            [{fty, off, val_ast}] -> {:ok, fty, off, val_ast}
            _ -> :no
          end
        else
          :no
        end

      _ ->
        :no
    end
  end

  defp compile_applied_lams(lam, args, env, exp, st, tail) do
    with {:ok, binds, body} <- peel_lams(lam, args, []) do
      # Evaluate every argument in the outer environment, then bind in order.
      res =
        Enum.reduce_while(binds, {:ok, [], [], st}, fn {qty, ty_ast, bname, arg_ast},
                                                       {:ok, lines, vals, st_acc} ->
          if erased_qty?(qty) do
            {:cont, {:ok, lines, vals, st_acc}}
          else
            with {:ok, bty} <- resolve_ty(ty_ast, st_acc.ctx),
                 {:ok, al, ae, aty, st_acc} <- compile_expr(arg_ast, env, bty, st_acc, nil),
                 :ok <- check_type_compat(aty, bty) do
              st_acc = register_type(bty, st_acc)
              {v, st_acc} = fresh_tmp(safe_ident(bname), st_acc)

              if large_struct_ty?(bty) do
                line = "var #{v}: #{wgsl_ty(bty, st_acc)} = #{ae};"

                {:cont,
                 {:ok, lines ++ al ++ [line], vals ++ [{bname, {:var_val, v, bty}}], st_acc}}
              else
                bound_ty = if bty == :nat, do: aty, else: bty
                line = "let #{v}: #{val_wgsl_ty(bty, st_acc)} = #{ae};"

                {:cont,
                 {:ok, lines ++ al ++ [line], vals ++ [{bname, {:val, v, bound_ty}}], st_acc}}
              end
            else
              {:error, _} = err -> {:halt, err}
            end
          end
        end)

      with {:ok, arg_lines, bound, st} <- res do
        env2 =
          Enum.reduce(bound, env, fn {bname, binding}, acc ->
            if bname == "_", do: acc, else: Map.put(acc, bname, binding)
          end)

        with {:ok, bl, be, rty, st} <- compile_expr(body, env2, exp, st, tail) do
          {:ok, arg_lines ++ bl, be, rty, st}
        end
      end
    end
  end

  defp peel_lams({:lam, q, ty, name, body}, [arg | rest], acc) do
    peel_lams(body, rest, [{q, ty, name, arg} | acc])
  end

  defp peel_lams(body, [], acc), do: {:ok, Enum.reverse(acc), body}
  defp peel_lams(_, _, _), do: {:error, "partial lambda application is outside the WGSL fragment"}

  defp compile_ctor_app(cname, args, env, st) do
    %{data: dname, index: idx, ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)

    with {:ok, dty} <- resolve_ty({:var, dname}, st.ctx) do
      st = register_type(dty, st)
      qtys = pi_qtys(ctor.type)

      live_args =
        args
        |> Enum.zip(qtys)
        |> Enum.flat_map(fn {a, q} ->
          if erased_qty?(q), do: [], else: [a]
        end)

      case dty do
        {:enum, _, _} ->
          {:ok, [], "#{idx}u", dty, st}

        {:struct, _, _, []} ->
          {:ok, [], "0u", dty, st}

        {:struct, _, _, fields} ->
          if length(live_args) != length(fields) do
            {:error, "constructor #{cname} arity mismatch"}
          else
            if arena_ty?(dty) do
              if Enum.all?(live_args, &all_zero_const?(&1, env, st, MapSet.new())) do
                w = type_words(dty)
                st = arena_note_alloc(st, w)
                {:ok, [], "muro_a_zero(#{w}u)", dty, st}
              else
                compiled =
                  live_args
                  |> Enum.zip(fields)
                  |> Enum.reduce_while({:ok, [], [], st}, fn {arg, {_fn, fty}},
                                                             {:ok, ls, es, st_a} ->
                    with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, fty, st_a, nil),
                         :ok <- check_type_compat(aty, fty) do
                      {:cont, {:ok, ls ++ al, es ++ [{ae, fty}], st_a}}
                    else
                      {:error, _} = err -> {:halt, err}
                    end
                  end)

                with {:ok, ls, aes, st} <- compiled do
                  w = type_words(dty)
                  {dst, st} = fresh_tmp("ar", st)
                  st = arena_note_alloc(st, w)
                  offsets = struct_field_offsets(fields)

                  {store_lines, st} =
                    Enum.zip(aes, offsets)
                    |> Enum.reduce({[], st}, fn {{ae, fty}, {_idx, _fn, _fty2, off}},
                                                {lacc, sacc} ->
                      {sl, sacc} = emit_arena_store_lines(arena_addr(dst, off), ae, fty, sacc)
                      {lacc ++ sl, sacc}
                    end)

                  {:ok, ls ++ ["let #{dst}: u32 = muro_a_alloc(#{w}u);"] ++ store_lines, dst, dty,
                   st}
                end
              end
            else
              compiled =
                live_args
                |> Enum.zip(fields)
                |> Enum.reduce_while({:ok, [], [], st}, fn {arg, {_fn, fty}},
                                                           {:ok, ls, es, st_a} ->
                  with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, fty, st_a, nil),
                       :ok <- check_type_compat(aty, fty) do
                    {:cont, {:ok, ls ++ al, es ++ [to_store_expr(ae, fty)], st_a}}
                  else
                    {:error, _} = err -> {:halt, err}
                  end
                end)

              with {:ok, ls, es, st} <- compiled do
                sname = wgsl_ty(dty, st)
                {:ok, ls, "#{sname}(#{Enum.join(es, ", ")})", dty, st}
              end
            end
          end
      end
    end
  end

  defp compile_if_else(setup, cond_expr, tbody, fbody, env, exp, st, tail) do
    compile_if_else_pre(setup, cond_expr, [], tbody, env, [], fbody, env, exp, st, tail)
  end

  defp compile_if_else_pre(
         setup,
         cond_expr,
         t_pre,
         tbody,
         t_env,
         f_pre,
         fbody,
         f_env,
         exp,
         st,
         tail,
         f_tail \\ :same
       ) do
    ft = if f_tail == :same, do: tail, else: f_tail
    cur0 = st.arena_cur

    if tail != nil do
      with {:ok, tl, te, tty, st_t} <- compile_expr(tbody, t_env, exp, st, tail),
           {:ok, fl, fe, fty, st_f} <-
             compile_expr(fbody, f_env, exp || tty, %{st_t | arena_cur: cur0}, ft),
           {:ok, rty} <- unify_branch_ty(tty, fty, exp) do
        st = %{st_f | arena_cur: max(st_t.arena_cur, st_f.arena_cur)}

        if tail == :ret_var and t_pre == [] and f_pre == [] and tl == [] and fl == [] and
             te != :tail_done and fe != :tail_done and
             select_safe_ty?(rty) and select_pure_expr?(te) and select_pure_expr?(fe) do
          {:ok, setup, emit_select_expr(cond_expr, te, fe, rty), rty, st}
        else
          t_block = finish_tail_branch(t_pre ++ tl, te, tail)
          f_block = finish_tail_branch(f_pre ++ fl, fe, ft)

          lines =
            setup ++
              ["if (#{cond_expr}) {"] ++
              indent(t_block) ++
              ["} else {"] ++
              indent(f_block) ++
              ["}"]

          {:ok, lines, :tail_done, rty, st}
        end
      end
    else
      with {:ok, tl, te, tty, st_t} <- compile_expr(tbody, t_env, exp, st, nil),
           {:ok, fl, fe, fty, st_f} <-
             compile_expr(fbody, f_env, exp || tty, %{st_t | arena_cur: cur0}, nil),
           {:ok, rty} <- merge_branch_ty(tty, fty) do
        st = %{st_f | arena_cur: max(st_t.arena_cur, st_f.arena_cur)}

        if t_pre == [] and f_pre == [] and tl == [] and fl == [] and
             select_safe_ty?(rty) and select_pure_expr?(te) and select_pure_expr?(fe) do
          {:ok, setup, emit_select_expr(cond_expr, te, fe, rty), rty, st}
        else
          st = register_type(rty, st)
          {res_var, st} = fresh_tmp("if", st)

          lines =
            setup ++
              ["var #{res_var}: #{val_wgsl_ty(rty, st)};", "if (#{cond_expr}) {"] ++
              indent(t_pre ++ tl ++ ["#{res_var} = #{te};"]) ++
              ["} else {"] ++
              indent(f_pre ++ fl ++ ["#{res_var} = #{fe};"]) ++
              ["}"]

          {:ok, lines, res_var, rty, st}
        end
      end
    end
  end

  defp select_safe_ty?(ty) when ty in [:u8, :u32, :nat, :unit, :f32, :wbool], do: true
  defp select_safe_ty?({:nat, _}), do: true
  defp select_safe_ty?({:enum, _, _}), do: true
  defp select_safe_ty?({:struct, _, _, []}), do: true
  defp select_safe_ty?(ty), do: arena_ty?(ty)

  defp select_pure_expr?(expr) when is_binary(expr) do
    byte_size(expr) <= 256 and
      not String.contains?(expr, ["/", "%", "["]) and
      not Regex.match?(~r/\b(?!select\b)[A-Za-z_][A-Za-z0-9_]*\s*\(/, expr)
  end

  defp emit_select_expr(cond_expr, "true", "false", :wbool), do: cond_expr
  defp emit_select_expr(cond_expr, "false", "true", :wbool), do: "(!(#{cond_expr}))"
  defp emit_select_expr(cond_expr, te, fe, _rty), do: "select(#{fe}, #{te}, #{cond_expr})"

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

  defp compile_mnat_switch(setup, ntmp, cases, default_body, env, exp, st, tail) do
    cur0 = st.arena_cur

    if tail != nil do
      compiled_cases =
        Enum.reduce_while(cases, {:ok, [], nil, cur0, st}, fn {k, cbody},
                                                              {:ok, acc, acc_ty, max_c, st_a} ->
          with {:ok, cl, ce, cty, st_a} <-
                 compile_expr(cbody, env, exp || acc_ty, %{st_a | arena_cur: cur0}, tail),
               {:ok, uty} <-
                 if(acc_ty == nil, do: {:ok, cty}, else: unify_branch_ty(acc_ty, cty, exp)) do
            block = finish_tail_branch(cl, ce, tail)
            {:cont, {:ok, acc ++ [{k, block}], uty, max(max_c, st_a.arena_cur), st_a}}
          else
            {:error, _} = err -> {:halt, err}
          end
        end)

      with {:ok, cblocks, acc_ty, max_c, st} <- compiled_cases,
           {:ok, dl, de, dty, st} <-
             compile_expr(default_body, env, exp || acc_ty, %{st | arena_cur: cur0}, tail),
           {:ok, uty} <- unify_branch_ty(acc_ty, dty, exp) do
        st = %{st | arena_cur: max(max_c, st.arena_cur)}
        dblock = finish_tail_branch(dl, de, tail)

        case_lines =
          Enum.flat_map(cblocks, fn {k, blk} ->
            ["case #{k}u: {"] ++ indent(blk) ++ ["}"]
          end) ++ ["default: {"] ++ indent(dblock) ++ ["}"]

        lines = setup ++ ["switch (#{ntmp}) {"] ++ indent(case_lines) ++ ["}"]
        {:ok, lines, :tail_done, uty, st}
      end
    else
      compiled_cases =
        Enum.reduce_while(cases, {:ok, [], nil, cur0, st}, fn {k, cbody},
                                                              {:ok, acc, acc_ty, max_c, st_a} ->
          with {:ok, cl, ce, cty, st_a} <-
                 compile_expr(cbody, env, exp || acc_ty, %{st_a | arena_cur: cur0}, nil),
               {:ok, uty} <- if(acc_ty == nil, do: {:ok, cty}, else: merge_branch_ty(acc_ty, cty)) do
            {:cont, {:ok, acc ++ [{k, cl, ce}], uty, max(max_c, st_a.arena_cur), st_a}}
          else
            {:error, _} = err -> {:halt, err}
          end
        end)

      with {:ok, cblocks, acc_ty, max_c, st} <- compiled_cases,
           {:ok, dl, de, dty, st} <-
             compile_expr(default_body, env, exp || acc_ty, %{st | arena_cur: cur0}, nil),
           {:ok, uty} <- merge_branch_ty(acc_ty, dty) do
        st = %{st | arena_cur: max(max_c, st.arena_cur)}
        st = register_type(uty, st)
        {res_var, st} = fresh_tmp("sw", st)

        case_lines =
          Enum.flat_map(cblocks, fn {k, cl, ce} ->
            ["case #{k}u: {"] ++ indent(cl ++ ["#{res_var} = #{ce};"]) ++ ["}"]
          end) ++ ["default: {"] ++ indent(dl ++ ["#{res_var} = #{de};"]) ++ ["}"]

        lines =
          setup ++
            ["var #{res_var}: #{val_wgsl_ty(uty, st)};", "switch (#{ntmp}) {"] ++
            indent(case_lines) ++ ["}"]

        {:ok, lines, res_var, uty, st}
      end
    end
  end

  defp finish_tail_branch(lines, :tail_done, _tail), do: lines
  defp finish_tail_branch(lines, expr, :ret_var), do: lines ++ ["_muro_ret = #{expr};"]
  defp finish_tail_branch(lines, _expr, %{mut_target: true}), do: lines ++ ["break;"]

  defp finish_tail_branch(lines, expr, _loop_tail),
    do: lines ++ ["_muro_ret = #{expr};", "break;"]

  defp unify_branch_ty(:tail, :tail, _exp), do: {:ok, :tail}
  defp unify_branch_ty(:tail, ty, _exp) when ty != :tail, do: {:ok, ty}
  defp unify_branch_ty(ty, :tail, _exp) when ty != :tail, do: {:ok, ty}
  defp unify_branch_ty(t1, t2, _exp), do: merge_branch_ty(t1, t2)

  defp merge_branch_ty(t1, t2) do
    cond do
      nat_ty?(t1) and nat_ty?(t2) ->
        {:ok, {:nat, max(nat_bound(t1), nat_bound(t2))}}

      true ->
        with :ok <- check_type_compat(t1, t2), do: {:ok, strip_nat_bound(t1)}
    end
  end

  defp enum_branch_ok?(cname, binders, st) do
    case Map.get(st.ctx.ctors, cname) do
      %{ctor: ctor} ->
        mask = ctor_live_mask(ctor)
        binders == [] or (length(binders) == length(mask) and filter_live(binders, mask) == [])

      nil ->
        binders == []
    end
  end

  defp compile_enum_chain(setup, _etmp, [{cname, _idx}], branches, env, exp, st, tail) do
    case Enum.find(branches, fn {c, _, _} -> c == cname end) do
      {_, binders, body} ->
        if enum_branch_ok?(cname, binders, st) do
          with {:ok, bl, be, rty, st} <- compile_expr(body, env, exp, st, tail) do
            {:ok, setup ++ bl, be, rty, st}
          end
        else
          {:error, "missing enum branch #{cname}"}
        end

      _ ->
        {:error, "missing enum branch #{cname}"}
    end
  end

  defp compile_enum_chain(setup, etmp, [{cname, idx} | rest], branches, env, exp, st, tail) do
    case Enum.find(branches, fn {c, _, _} -> c == cname end) do
      {_, binders, tbody} ->
        if not enum_branch_ok?(cname, binders, st) do
          {:error, "missing enum branch #{cname}"}
        else
          cur0 = st.arena_cur

          if tail != nil do
            with {:ok, tl, te, tty, st_t} <- compile_expr(tbody, env, exp, st, tail),
                 {:ok, rl, re, rty, st_r} <-
                   compile_enum_chain(
                     [],
                     etmp,
                     rest,
                     branches,
                     env,
                     exp || tty,
                     %{st_t | arena_cur: cur0},
                     tail
                   ),
                 {:ok, uty} <- unify_branch_ty(tty, rty, exp) do
              st = %{st_r | arena_cur: max(st_t.arena_cur, st_r.arena_cur)}

              lines =
                setup ++
                  ["if (#{etmp} == #{idx}u) {"] ++
                  indent(finish_tail_branch(tl, te, tail)) ++
                  ["} else {"] ++
                  indent(finish_tail_branch(rl, re, tail)) ++
                  ["}"]

              {:ok, lines, :tail_done, uty, st}
            end
          else
            with {:ok, tl, te, tty, st_t} <- compile_expr(tbody, env, exp, st, nil),
                 {:ok, rl, re, rty, st_r} <-
                   compile_enum_chain(
                     [],
                     etmp,
                     rest,
                     branches,
                     env,
                     exp || tty,
                     %{st_t | arena_cur: cur0},
                     nil
                   ),
                 {:ok, uty} <- merge_branch_ty(tty, rty) do
              st = %{st_r | arena_cur: max(st_t.arena_cur, st_r.arena_cur)}
              st = register_type(uty, st)
              {res_var, st} = fresh_tmp("sw", st)

              lines =
                setup ++
                  ["var #{res_var}: #{val_wgsl_ty(uty, st)};", "if (#{etmp} == #{idx}u) {"] ++
                  indent(tl ++ ["#{res_var} = #{te};"]) ++
                  ["} else {"] ++
                  indent(rl ++ ["#{res_var} = #{re};"]) ++
                  ["}"]

              {:ok, lines, res_var, uty, st}
            end
          end
        end

      _ ->
        {:error, "missing enum branch #{cname}"}
    end
  end

  # ---------------------------------------------------------------------
  # Helper Function Compilation & Tail-Recursive Nat Loop Lowering
  # ---------------------------------------------------------------------

  defp compile_def_call(name, args, env, _exp, st, tail) do
    case tail do
      %{name: ^name, params: tparams, rem_idx: rem_idx, pred_var: pred_var, live_mask: mask}
      when pred_var != nil ->
        live_args = filter_live(args, mask)

        if length(live_args) != length(tparams) do
          {:error, "recursive call #{name} arity mismatch"}
        else
          # Verify strict descent on rem_idx
          rem_arg = Enum.at(live_args, rem_idx)

          case rem_arg do
            {:var, vname} when map_size(env) > 0 ->
              case Map.get(env, vname) do
                {:val, ^pred_var, nty} ->
                  if nat_ty?(nty) do
                    emit_tail_continue(live_args, tparams, env, st)
                  else
                    {:error, "recursion is outside the WGSL fragment"}
                  end

                _ ->
                  {:error, "recursion is outside the WGSL fragment"}
              end

            _ ->
              {:error, "recursion is outside the WGSL fragment"}
          end
        end

      _ ->
        with {:ok, sig} <- fn_sig(name, st) do
          live_args = filter_live(args, sig.live_mask)

          if length(live_args) != length(sig.params) do
            {:error, "call #{name} arity mismatch"}
          else
            compiled =
              live_args
              |> Enum.zip(sig.params)
              |> Enum.with_index()
              |> Enum.reduce_while({:ok, [], [], MapSet.new(), %{}, st}, fn {{arg, {_pn, pty}},
                                                                             idx},
                                                                            {:ok, ls, es,
                                                                             used_roots, nbounds,
                                                                             st_a} ->
                if large_struct_ty?(pty) do
                  case direct_ptr_arg(arg, pty, env, used_roots) do
                    {:ok, pexpr, used_roots2} ->
                      {:cont, {:ok, ls, es ++ [pexpr], used_roots2, nbounds, st_a}}

                    :copy ->
                      with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, pty, st_a, nil),
                           :ok <- check_type_compat(aty, pty) do
                        st_a = register_type(pty, st_a)
                        {tmp, st_a} = fresh_tmp("arg", st_a)
                        decl = "var #{tmp}: #{wgsl_ty(pty, st_a)} = #{ae};"

                        {:cont,
                         {:ok, ls ++ al ++ [decl], es ++ ["&#{tmp}"], used_roots, nbounds, st_a}}
                      else
                        {:error, _} = err -> {:halt, err}
                      end
                  end
                else
                  with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, pty, st_a, nil),
                       :ok <- check_type_compat(aty, pty) do
                    nbounds2 =
                      if pty == :nat,
                        do: Map.put(nbounds, idx, nat_bound(aty)),
                        else: nbounds

                    {:cont, {:ok, ls ++ al, es ++ [ae], used_roots, nbounds2, st_a}}
                  else
                    {:error, _} = err -> {:halt, err}
                  end
                end
              end)

            with {:ok, ls, es, _used_roots, arg_nat_bounds, st} <- compiled,
                 {:ok, fmeta, st} <- ensure_fn(name, sig, arg_nat_bounds, st) do
              case fmeta.mut_param do
                nil ->
                  ret_keep =
                    if arena_ty?(fmeta.ret_ty) and fmeta.arena_peak > 0,
                      do: type_words(fmeta.ret_ty),
                      else: 0

                  st = arena_note_call(st, fmeta.arena_peak, ret_keep)

                  {:ok, ls, "#{fmeta.wgsl_name}(#{Enum.join(es, ", ")})", fmeta.ret_ty_bounded,
                   st}

                mut_idx ->
                  arg_k = Enum.at(live_args, mut_idx)
                  es_k = Enum.at(es, mut_idx)

                  if fresh_arena_expr?(arg_k, env, st) do
                    {dst, bind_lines, st} =
                      if Regex.match?(~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, es_k) do
                        {es_k, [], st}
                      else
                        {v, st} = fresh_tmp("mut", st)
                        {v, ["let #{v}: u32 = #{es_k};"], st}
                      end

                    es2 = List.replace_at(es, mut_idx, dst)
                    st = arena_note_call(st, fmeta.arena_peak, 0)

                    {:ok, ls ++ bind_lines ++ ["#{fmeta.wgsl_name}(#{Enum.join(es2, ", ")});"],
                     dst, fmeta.ret_ty_bounded, st}
                  else
                    w = type_words(fmeta.ret_ty)
                    {dst, st} = fresh_tmp("mut", st)
                    st = arena_note_alloc(st, w)
                    es2 = List.replace_at(es, mut_idx, dst)
                    st = arena_note_call(st, fmeta.arena_peak, 0)

                    {:ok,
                     ls ++
                       [
                         "let #{dst}: u32 = muro_a_alloc(#{w}u);",
                         "muro_a_copy(#{dst}, #{es_k}, #{w}u);",
                         "#{fmeta.wgsl_name}(#{Enum.join(es2, ", ")});"
                       ], dst, fmeta.ret_ty_bounded, st}
                  end
              end
            end
          end
        end
    end
  end

  defp direct_ptr_arg({:ann, e, _}, pty, env, used_roots),
    do: direct_ptr_arg(e, pty, env, used_roots)

  defp direct_ptr_arg({:var, vname}, pty, env, used_roots) do
    case Map.get(env, vname) do
      {:ptr, expr, root, ^pty} ->
        if MapSet.member?(used_roots, root),
          do: :copy,
          else: {:ok, expr, MapSet.put(used_roots, root)}

      {:var_val, expr, ^pty} ->
        if MapSet.member?(used_roots, expr),
          do: :copy,
          else: {:ok, "&#{expr}", MapSet.put(used_roots, expr)}

      _ ->
        :copy
    end
  end

  defp direct_ptr_arg(_, _pty, _env, _used_roots), do: :copy

  defp fresh_arena_expr?(ast, env, st) do
    case unwrap_ann(ast) do
      {:pair, _, _} ->
        true

      {:var, name} ->
        not Map.has_key?(env, name) and Map.has_key?(st.ctx.runs, name) and
          all_zero_const?(ast, env, st, MapSet.new())

      {:def, name} ->
        Map.has_key?(st.ctx.runs, name) and all_zero_const?(ast, env, st, MapSet.new())

      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{hk, fname}, _args} when hk in [:var, :def] ->
            cond do
              hk == :var and Map.has_key?(env, fname) ->
                false

              Map.has_key?(st.ctx.ctors, fname) ->
                true

              Map.has_key?(st.ctx.runs, fname) ->
                detect_ctor_wrapper(fname, st) != :no or
                  all_zero_const?(app, env, st, MapSet.new()) or
                  fn_compiled_as_mut?(fname, st)

              true ->
                false
            end

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp fn_compiled_as_mut?(fname, st) do
    Enum.any?(st.fns, fn
      {{^fname, _}, %{mut_param: mp}} when is_integer(mp) -> true
      _ -> false
    end)
  end

  defp try_match_inplace_arena_update(arg, pname, vslot, pty, env, st) do
    with {:val, ^vslot, ^pty} <- Map.get(env, pname),
         {{hk, fname}, raw_args} when hk in [:var, :def] <- collect_apps(unwrap_ann(arg), []),
         false <- hk == :var and Map.has_key?(env, fname),
         {:ok, spec} <- detect_arena_update_fn(fname, st),
         true <- spec.struct_ty == pty,
         true <- length(raw_args) == length(spec.live_mask),
         live_args <- filter_live(raw_args, spec.live_mask),
         true <- length(live_args) == spec.arity,
         {:var, ^pname} <- unwrap_ann(Enum.at(live_args, spec.t_idx)) do
      {:ok, spec, Enum.at(live_args, spec.i_idx), Enum.at(live_args, spec.v_idx)}
    else
      _ -> :no
    end
  end

  defp same_offset_layout?(s1, s2) do
    s1.struct_ty == s2.struct_ty and
      s1.elem_ty == s2.elem_ty and
      s1.case_offs == s2.case_offs and
      s1.def_off == s2.def_off and
      Enum.map(s1.cases, &elem(&1, 0)) == Enum.map(s2.cases, &elem(&1, 0))
  end

  defp match_arena_get_call(ast, pname, spec, idx_ast, env, st) do
    with {{hk, gname}, raw_args} when hk in [:var, :def] <- collect_apps(unwrap_ann(ast), []),
         false <- hk == :var and Map.has_key?(env, gname),
         {:ok, gspec} <- detect_arena_get_fn(gname, st),
         true <- same_offset_layout?(spec, gspec),
         true <- length(raw_args) == length(gspec.live_mask),
         live_args <- filter_live(raw_args, gspec.live_mask),
         true <- length(live_args) == gspec.arity,
         {:var, ^pname} <- unwrap_ann(Enum.at(live_args, gspec.t_idx)),
         true <- unwrap_ann(Enum.at(live_args, gspec.i_idx)) == unwrap_ann(idx_ast) do
      :ok
    else
      _ -> :no
    end
  end

  defp try_compile_mut_call_on_target(
         call_ast,
         target_match_fn,
         target_ptr_expr,
         target_ty,
         forbidden_arena_vars,
         env,
         st
       ) do
    with {{hk, fname}, raw_args} when hk in [:var, :def] <- collect_apps(unwrap_ann(call_ast), []),
         false <- hk == :var and Map.has_key?(env, fname),
         true <- Map.has_key?(st.ctx.runs, fname),
         {:ok, sig} <- fn_sig(fname, st),
         true <- sig.ret_ty == target_ty,
         true <- length(raw_args) == length(sig.live_mask),
         live_args <- filter_live(raw_args, sig.live_mask),
         true <- length(live_args) == length(sig.params),
         cand_idx when is_integer(cand_idx) <-
           Enum.find_index(Enum.zip(live_args, sig.params), fn {a, {_pn, pty}} ->
             pty == target_ty and target_match_fn.(a)
           end),
         true <-
           live_args
           |> Enum.zip(sig.params)
           |> Enum.with_index()
           |> Enum.all?(fn {{a, {_pn, pty}}, i} ->
             i == cand_idx or not arena_ty?(pty) or
               not Enum.any?(forbidden_arena_vars, &mentions_var?(&1, a))
           end) do
      compiled_other =
        live_args
        |> Enum.zip(sig.params)
        |> Enum.with_index()
        |> Enum.reduce_while({:ok, [], [], MapSet.new(), %{}, st}, fn {{a, {_pn, pty}}, idx},
                                                                      {:ok, ls, es, used_roots,
                                                                       nbounds, st_a} ->
          cond do
            idx == cand_idx ->
              {:cont, {:ok, ls, es ++ [:target_slot], used_roots, nbounds, st_a}}

            large_struct_ty?(pty) ->
              case direct_ptr_arg(a, pty, env, used_roots) do
                {:ok, pexpr, used_roots2} ->
                  {:cont, {:ok, ls, es ++ [pexpr], used_roots2, nbounds, st_a}}

                :copy ->
                  with {:ok, al, ae, aty, st_a} <- compile_expr(a, env, pty, st_a, nil),
                       :ok <- check_type_compat(aty, pty) do
                    st_a = register_type(pty, st_a)
                    {tmp, st_a} = fresh_tmp("arg", st_a)
                    decl = "var #{tmp}: #{wgsl_ty(pty, st_a)} = #{ae};"

                    {:cont,
                     {:ok, ls ++ al ++ [decl], es ++ ["&#{tmp}"], used_roots, nbounds, st_a}}
                  else
                    {:error, _} = err -> {:halt, err}
                  end
              end

            true ->
              with {:ok, al, ae, aty, st_a} <- compile_expr(a, env, pty, st_a, nil),
                   :ok <- check_type_compat(aty, pty) do
                nbounds2 =
                  if pty == :nat, do: Map.put(nbounds, idx, nat_bound(aty)), else: nbounds

                {arg_lines, arg_expr, st_a} =
                  if Regex.match?(~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, ae) or
                       Regex.match?(~r/\A[0-9]+u\z/, ae) or ae in ["true", "false"] do
                    {al, ae, st_a}
                  else
                    st_a = register_type(pty, st_a)
                    {tv, st_a} = fresh_tmp("ma", st_a)
                    {al ++ ["let #{tv}: #{val_wgsl_ty(pty, st_a)} = #{ae};"], tv, st_a}
                  end

                {:cont, {:ok, ls ++ arg_lines, es ++ [arg_expr], used_roots, nbounds2, st_a}}
              else
                {:error, _} = err -> {:halt, err}
              end
          end
        end)

      with {:ok, ls, es, _used_roots, arg_nat_bounds, st_c} <- compiled_other,
           {:ok, fmeta, st_c} <- ensure_fn(fname, sig, arg_nat_bounds, st_c),
           ^cand_idx <- fmeta.mut_param do
        es_final =
          Enum.map(es, fn
            :target_slot -> target_ptr_expr
            other -> other
          end)

        st_c = arena_note_call(st_c, fmeta.arena_peak, 0)
        {:ok, ls, "#{fmeta.wgsl_name}(#{Enum.join(es_final, ", ")});", st_c}
      else
        _ -> :no
      end
    else
      _ -> :no
    end
  end

  defp emit_tail_continue(live_args, tparams, env, st) do
    other_mut_mentions? = fn my_idx, pname ->
      live_args
      |> Enum.zip(tparams)
      |> Enum.with_index()
      |> Enum.any?(fn
        {{_a, {:invariant, _, _}}, _idx} -> false
        {{_a, _}, ^my_idx} -> false
        {{other_arg, _}, _idx} -> mentions_var?(pname, other_arg)
      end)
    end

    res =
      live_args
      |> Enum.zip(tparams)
      |> Enum.with_index()
      |> Enum.reduce_while({:ok, [], [], [], st}, fn
        {{_arg, {:invariant, _pvar, _pty}}, _my_idx}, {:ok, ls, assigns, arena_muts, st_a} ->
          {:cont, {:ok, ls, assigns, arena_muts, st_a}}

        {{arg, {:mut_arena, pname, vslot, pty}}, my_idx}, {:ok, ls, assigns, arena_muts, st_a} ->
          slot_isolated? = not other_mut_mentions?.(my_idx, pname)

          case try_match_inplace_arena_update(arg, pname, vslot, pty, env, st_a) do
            {:ok, spec, idx_arg, val_arg} ->
              with {:ok, il, ie, ity, st_a} <- compile_expr(idx_arg, env, :nat, st_a, nil),
                   true <- nat_ty?(ity) do
                {iv, st_a} = fresh_tmp("ui", st_a)
                idx_eval = il ++ ["let #{iv}: u32 = #{ie};"]

                {off_lines, off_expr, st_off} =
                  arena_offset_lines_and_expr(iv, spec.cases, spec.case_offs, spec.def_off, st_a)

                sub_ptr = "(#{vslot} + #{off_expr})"

                mut_field_res =
                  if slot_isolated? and arena_ty?(spec.elem_ty) do
                    try_compile_mut_call_on_target(
                      val_arg,
                      fn a ->
                        match_arena_get_call(a, pname, spec, idx_arg, env, st_off) == :ok
                      end,
                      sub_ptr,
                      spec.elem_ty,
                      MapSet.new([pname]),
                      env,
                      st_off
                    )
                  else
                    :no
                  end

                case mut_field_res do
                  {:ok, mls, mcall, st_m} ->
                    {:cont,
                     {:ok, ls ++ idx_eval ++ mls, assigns,
                      arena_muts ++ [{:mut_stmt, off_lines ++ [mcall]}], st_m}}

                  :no ->
                    with {:ok, vl, ve, vty, st_a} <-
                           compile_expr(val_arg, env, spec.elem_ty, st_a, nil),
                         :ok <- check_type_compat(vty, spec.elem_ty) do
                      st_a = register_type(spec.elem_ty, st_a)
                      {vv, st_a} = fresh_tmp("uv", st_a)

                      eval_lines =
                        idx_eval ++
                          vl ++
                          ["let #{vv}: #{val_wgsl_ty(spec.elem_ty, st_a)} = #{ve};"]

                      {:cont,
                       {:ok, ls ++ eval_lines, assigns,
                        arena_muts ++ [{:inplace, vslot, spec, iv, vv}], st_a}}
                    else
                      {:error, _} = err -> {:halt, err}
                    end
                end
              else
                false -> {:halt, {:error, "non-Nat index in arena update"}}
                {:error, _} = err -> {:halt, err}
              end

            :no ->
              mut_direct_res =
                if slot_isolated? do
                  try_compile_mut_call_on_target(
                    arg,
                    fn a -> unwrap_ann(a) == {:var, pname} end,
                    vslot,
                    pty,
                    MapSet.new([pname]),
                    env,
                    st_a
                  )
                else
                  :no
                end

              case mut_direct_res do
                {:ok, mls, mcall, st_m} ->
                  {:cont, {:ok, ls ++ mls, assigns, arena_muts ++ [{:mut_stmt, [mcall]}], st_m}}

                :no ->
                  with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, pty, st_a, nil),
                       :ok <- check_type_compat(aty, pty) do
                    if al == [] and ae == vslot do
                      {:cont, {:ok, ls, assigns, arena_muts, st_a}}
                    else
                      {nv, st_a} = fresh_tmp("nx", st_a)
                      st_a = register_type(pty, st_a)

                      {:cont,
                       {:ok, ls ++ al ++ ["let #{nv}: u32 = #{ae};"], assigns,
                        arena_muts ++ [{:full_copy, vslot, nv, type_words(pty)}], st_a}}
                    end
                  else
                    {:error, _} = err -> {:halt, err}
                  end
              end
          end

        {{arg, {:mut, pvar, pty}}, _my_idx}, {:ok, ls, assigns, arena_muts, st_a} ->
          with {:ok, al, ae, aty, st_a} <- compile_expr(arg, env, pty, st_a, nil),
               :ok <- check_type_compat(aty, pty) do
            if al == [] and ae == pvar do
              {:cont, {:ok, ls, assigns, arena_muts, st_a}}
            else
              {nv, st_a} = fresh_tmp("nx", st_a)
              st_a = register_type(pty, st_a)

              {:cont,
               {:ok, ls ++ al ++ ["let #{nv}: #{val_wgsl_ty(pty, st_a)} = #{ae};"],
                assigns ++ ["#{pvar} = #{nv};"], arena_muts, st_a}}
            end
          else
            {:error, _} = err -> {:halt, err}
          end
      end)

    with {:ok, ls, assigns, arena_muts, st} <- res do
      {arena_src_muts, reg_src_muts} =
        Enum.split_with(arena_muts, fn
          {:full_copy, _, _, _} -> true
          {:inplace, _, spec, _, _} -> arena_ty?(spec.elem_ty)
          {:mut_stmt, _} -> false
        end)

      {arena_src_lines, st} =
        case arena_src_muts do
          [] ->
            {[], st}

          [single] ->
            emit_single_arena_mut(single, st)

          many ->
            {stage_lines, staged, st} =
              Enum.reduce(many, {[], [], st}, fn
                {:full_copy, vslot, nv, w}, {lacc, sacc, st_a} ->
                  {stg, st_a} = fresh_tmp("stg", st_a)
                  st_a = arena_note_alloc(st_a, w)

                  {lacc ++
                     [
                       "let #{stg}: u32 = muro_a_alloc(#{w}u);",
                       "muro_a_copy(#{stg}, #{nv}, #{w}u);"
                     ], sacc ++ [{:full_copy, vslot, stg, w}], st_a}

                {:inplace, vslot, spec, iv, vv}, {lacc, sacc, st_a} ->
                  w = type_words(spec.elem_ty)
                  {stg, st_a} = fresh_tmp("stg", st_a)
                  st_a = arena_note_alloc(st_a, w)

                  {lacc ++
                     [
                       "let #{stg}: u32 = muro_a_alloc(#{w}u);",
                       "muro_a_copy(#{stg}, #{vv}, #{w}u);"
                     ], sacc ++ [{:inplace, vslot, spec, iv, stg}], st_a}
              end)

            {copy_back, st} =
              Enum.reduce(staged, {[], st}, fn item, {lacc, st_a} ->
                {il, st_a} = emit_single_arena_mut(item, st_a)
                {lacc ++ il, st_a}
              end)

            {stage_lines ++ copy_back, st}
        end

      {reg_src_lines, st} =
        Enum.reduce(reg_src_muts, {[], st}, fn item, {lacc, st_a} ->
          {il, st_a} = emit_single_arena_mut(item, st_a)
          {lacc ++ il, st_a}
        end)

      {:ok,
       ls ++ arena_src_lines ++ reg_src_lines ++ assigns ++ [@loop_sp_reset_marker, "continue;"],
       :tail_done, :tail, st}
    end
  end

  defp emit_single_arena_mut({:mut_stmt, lines}, st), do: {lines, %{st | arena_used: true}}

  defp emit_single_arena_mut({:full_copy, vslot, nv, w}, st) do
    {["muro_a_copy(#{vslot}, #{nv}, #{w}u);"], %{st | arena_used: true}}
  end

  defp emit_single_arena_mut({:inplace, vslot, spec, iv, vv}, st) do
    {off_lines, off_expr, st} =
      arena_offset_lines_and_expr(iv, spec.cases, spec.case_offs, spec.def_off, st)

    {store_lines, st} = emit_arena_store_lines("(#{vslot} + #{off_expr})", vv, spec.elem_ty, st)
    {off_lines ++ store_lines, st}
  end

  defp fn_sig(name, st) do
    cond do
      MapSet.member?(st.compiling, name) ->
        {:error, "recursion is outside the U32 fragment"}

      not Map.has_key?(st.ctx.runs, name) ->
        {:error, "unknown definition #{name} in WGSL fragment"}

      true ->
        defn = Map.fetch!(st.ctx.runs, name)

        case check_hard_forbidden(defn.type) || check_hard_forbidden(defn.body) do
          nil ->
            {lam_params, body} = lams(defn.body)
            {pi_params, ret_ast} = pis(defn.type)

            if length(lam_params) != length(pi_params) do
              {:error, "function #{name} is partially abstracted"}
            else
              live_mask = Enum.map(pi_params, fn {q, _, _} -> not erased_qty?(q) end)

              with {:ok, ret_ty} <- resolve_ty(ret_ast, st.ctx),
                   {:ok, live_params} <- resolve_live_params(lam_params, pi_params, st.ctx) do
                {:ok,
                 %{
                   defn: defn,
                   body: body,
                   live_mask: live_mask,
                   params: live_params,
                   all_param_names: MapSet.new(lam_params, &elem(&1, 2)),
                   ret_ty: ret_ty
                 }}
              end
            end

          reason ->
            {:error, reason}
        end
    end
  end

  defp ensure_fn(name, sig, arg_nat_bounds, st) do
    sorted_bounds = Enum.sort(arg_nat_bounds)
    all_max? = Enum.all?(sorted_bounds, fn {_i, b} -> b >= @u32_max end)
    spec_key = if all_max?, do: {name, :generic}, else: {name, sorted_bounds}

    cond do
      Map.has_key?(st.fns, {name, :generic}) and
          (sig.ret_ty != :nat or nat_bound(st.fns[{name, :generic}].ret_ty_bounded) < @u32_max or
             all_max?) ->
        {:ok, Map.fetch!(st.fns, {name, :generic}), st}

      Map.has_key?(st.fns, spec_key) ->
        {:ok, Map.fetch!(st.fns, spec_key), st}

      not all_max? and sig.ret_ty != :nat ->
        generic_bounds = Map.new(arg_nat_bounds, fn {i, _} -> {i, @u32_max} end)

        case compile_def(name, sig, {name, :generic}, generic_bounds, st) do
          {:ok, meta, st_out} ->
            {:ok, meta, st_out}

          {:error, {:nat_overflow, _}} ->
            compile_def(name, sig, spec_key, arg_nat_bounds, st)

          {:error, _} = err ->
            err
        end

      true ->
        compile_def(name, sig, spec_key, arg_nat_bounds, st)
    end
  end

  defp alloc_fn_wgsl_name(name, st) do
    base = "muro_f_#{safe_ident(name)}"
    wgsl_name = fresh_ident(base, st.fn_wgsl_names)
    {wgsl_name, %{st | fn_wgsl_names: MapSet.put(st.fn_wgsl_names, wgsl_name)}}
  end

  defp compile_def(name, sig, fn_key, param_bounds, st) do
    %{body: body, live_mask: live_mask, params: live_params, ret_ty: ret_ty} = sig
    st = register_type(ret_ty, st)
    st = Enum.reduce(live_params, st, fn {_pn, pty}, acc -> register_type(pty, acc) end)
    {wgsl_name, st} = alloc_fn_wgsl_name(name, st)

    is_self_rec = not MapSet.member?(sig.all_param_names, name) and mentions_var?(name, body)
    saved_cur = st.arena_cur
    saved_peak = st.arena_peak
    st_in = %{st | compiling: MapSet.put(st.compiling, name), arena_cur: 0, arena_peak: 0}

    result =
      if is_self_rec do
        case find_mut_loop_param(name, live_params, live_mask, ret_ty, body) do
          {:ok, mut_idx} ->
            with {:ok, src, rtb, peak, st_o} <-
                   compile_mut_tail_loop_fn(
                     name,
                     wgsl_name,
                     live_params,
                     live_mask,
                     ret_ty,
                     mut_idx,
                     body,
                     param_bounds,
                     st_in
                   ) do
              {:ok, src, rtb, peak, mut_idx, st_o}
            end

          :none ->
            with {:ok, src, rtb, peak, st_o} <-
                   compile_tail_loop_fn(
                     name,
                     wgsl_name,
                     live_params,
                     live_mask,
                     ret_ty,
                     body,
                     param_bounds,
                     st_in
                   ) do
              {:ok, src, rtb, peak, nil, st_o}
            end
        end
      else
        case try_compile_mut_plain_fn(
               name,
               wgsl_name,
               live_params,
               ret_ty,
               body,
               param_bounds,
               st_in
             ) do
          {:ok, src, rtb, peak, mut_idx, st_o} ->
            {:ok, src, rtb, peak, mut_idx, st_o}

          :not_mut ->
            with {:ok, src, rtb, peak, st_o} <-
                   compile_plain_fn(
                     name,
                     wgsl_name,
                     live_params,
                     live_mask,
                     ret_ty,
                     body,
                     param_bounds,
                     st_in
                   ) do
              {:ok, src, rtb, peak, nil, st_o}
            end

          {:error, _} = err ->
            err
        end
      end

    with {:ok, src, ret_ty_bounded, fn_arena_peak, mut_param, st_out} <- result do
      meta = %{
        name: name,
        wgsl_name: wgsl_name,
        params: live_params,
        live_mask: live_mask,
        ret_ty: ret_ty,
        ret_ty_bounded: ret_ty_bounded,
        arena_peak: fn_arena_peak,
        mut_param: mut_param,
        src: src
      }

      st_final = %{
        st_out
        | compiling: MapSet.delete(st_out.compiling, name),
          arena_cur: saved_cur,
          arena_peak: saved_peak,
          fns: Map.put(st_out.fns, fn_key, meta),
          fn_order: st_out.fn_order ++ [fn_key]
      }

      {:ok, meta, st_final}
    end
  end

  defp find_mut_loop_param(name, live_params, live_mask, ret_ty, body) do
    if arena_ty?(ret_ty) do
      case find_loop_nat_param(live_params, body) do
        {:ok, rem_idx} ->
          inv = find_invariant_params(name, live_params, live_mask, rem_idx, body)

          live_params
          |> Enum.with_index()
          |> Enum.find_value(:none, fn {{pname, pty}, idx} ->
            if idx != rem_idx and not MapSet.member?(inv, idx) and pty == ret_ty and
                 all_exit_leaves_are_var?(body, name, pname) do
              {:ok, idx}
            else
              nil
            end
          end)

        :error ->
          :none
      end
    else
      :none
    end
  end

  defp all_exit_leaves_are_var?(term, fn_name, target_var) do
    case unwrap_ann(term) do
      {:var, ^target_var} ->
        true

      {:mwbool, _s, _mv, _mot, branches} ->
        Enum.all?(branches, fn {_c, _bs, b} ->
          all_exit_leaves_are_var?(b, fn_name, target_var)
        end)

      {:mnat, _s, _mv, _mot, zb, pn, sb} ->
        all_exit_leaves_are_var?(zb, fn_name, target_var) and
          pn != target_var and all_exit_leaves_are_var?(sb, fn_name, target_var)

      {:mopt, _s, _mv, _mot, branches} ->
        Enum.all?(branches, fn {_c, bs, b} ->
          target_var not in bs and all_exit_leaves_are_var?(b, fn_name, target_var)
        end)

      {:munit, _s, _mv, _mot, ub} ->
        all_exit_leaves_are_var?(ub, fn_name, target_var)

      {:mdata, _s, _mv, _mot, branches} ->
        Enum.all?(branches, fn {_c, bs, b} ->
          target_var not in bs and all_exit_leaves_are_var?(b, fn_name, target_var)
        end)

      {:letp, _s, a, b, body} ->
        target_var != a and target_var != b and
          all_exit_leaves_are_var?(body, fn_name, target_var)

      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{:lam, _, _, _, _} = lam, args} ->
            case peel_lams(lam, args, []) do
              {:ok, binds, body} ->
                not Enum.any?(binds, fn {_q, _ty, bn, _arg} -> bn == target_var end) and
                  all_exit_leaves_are_var?(body, fn_name, target_var)

              _ ->
                false
            end

          {{hk, ^fn_name}, _args} when hk in [:var, :def] ->
            true

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp try_compile_mut_plain_fn(name, wgsl_name, live_params, ret_ty, body, param_bounds, st) do
    if not arena_ty?(ret_ty) do
      :not_mut
    else
      case detect_arena_update_fn(name, %{st | compiling: MapSet.delete(st.compiling, name)}) do
        {:ok, spec} ->
          {sig_parts, env} = build_plain_fn_env(live_params, param_bounds, st)
          {t_name, _} = Enum.at(live_params, spec.t_idx)
          {i_name, _} = Enum.at(live_params, spec.i_idx)
          {v_name, _} = Enum.at(live_params, spec.v_idx)
          {:val, t_var, _} = Map.fetch!(env, t_name)
          {:val, i_var, _} = Map.fetch!(env, i_name)
          {:val, v_var, _} = Map.fetch!(env, v_name)
          st = register_type(spec.elem_ty, st)

          {off_lines, off_expr, st} =
            arena_offset_lines_and_expr(i_var, spec.cases, spec.case_offs, spec.def_off, st)

          {store_lines, st} =
            emit_arena_store_lines("(#{t_var} + #{off_expr})", v_var, spec.elem_ty, st)

          lines = off_lines ++ store_lines

          src = """
          fn #{wgsl_name}(#{Enum.join(sig_parts, ", ")}) {
          #{Enum.map_join(lines, "\n", &"    #{&1}")}
          }
          """

          {:ok, src, ret_ty, 0, spec.t_idx, %{st | arena_used: true}}

        :no ->
          cands =
            live_params
            |> Enum.with_index()
            |> Enum.filter(fn {{_pn, pty}, _i} -> pty == ret_ty end)

          Enum.reduce_while(cands, :not_mut, fn {{pname, _pty}, mut_idx}, _acc ->
            {sig_parts, env} = build_plain_fn_env(live_params, param_bounds, st)
            {:val, dst_var, _} = Map.fetch!(env, pname)

            case compile_mut_expr(body, pname, dst_var, ret_ty, MapSet.new(), env, nil, st) do
              {:ok, bl, st_o} ->
                lines =
                  if st_o.arena_peak > 0 do
                    ["let _muro_fn_sp: u32 = muro_sp;"] ++ bl ++ ["muro_sp = _muro_fn_sp;"]
                  else
                    bl
                  end

                src = """
                fn #{wgsl_name}(#{Enum.join(sig_parts, ", ")}) {
                #{Enum.map_join(lines, "\n", &"    #{&1}")}
                }
                """

                {:halt, {:ok, src, ret_ty, st_o.arena_peak, mut_idx, %{st_o | arena_used: true}}}

              :not_mut ->
                {:cont, :not_mut}

              {:error, _} = err ->
                {:halt, err}
            end
          end)
      end
    end
  end

  defp build_plain_fn_env(live_params, param_bounds, st) do
    live_params
    |> Enum.with_index()
    |> Enum.reduce({[], %{}}, fn {{pname, pty}, i}, {parts, eacc} ->
      v = "p#{i}_#{safe_ident(pname)}"

      if large_struct_ty?(pty) do
        {parts ++ ["#{v}: ptr<function, #{wgsl_ty(pty, st)}>"],
         Map.put(eacc, pname, {:ptr, v, v, pty})}
      else
        bound_pty = if pty == :nat, do: {:nat, Map.get(param_bounds, i, @u32_max)}, else: pty
        {parts ++ ["#{v}: #{val_wgsl_ty(pty, st)}"], Map.put(eacc, pname, {:val, v, bound_pty})}
      end
    end)
  end

  defp compile_mut_expr(term, target_var, dst_expr, target_ty, forbidden, env, destr, st) do
    case unwrap_ann(term) do
      {:var, ^target_var} ->
        {:ok, [], st}

      {:mwbool, scrut, _mv, _mot, branches} ->
        with {:ok, sl, se, :wbool, st} <- compile_expr(scrut, env, :wbool, st, nil),
             {_, [], tbody} <- Enum.find(branches, fn {c, _, _} -> c == "wtrue" end) || :not_mut,
             {_, [], fbody} <- Enum.find(branches, fn {c, _, _} -> c == "wfalse" end) || :not_mut do
          cur0 = st.arena_cur

          with {:ok, tl, st_t} <-
                 compile_mut_expr(
                   tbody,
                   target_var,
                   dst_expr,
                   target_ty,
                   forbidden,
                   env,
                   destr,
                   st
                 ),
               {:ok, fl, st_f} <-
                 compile_mut_expr(
                   fbody,
                   target_var,
                   dst_expr,
                   target_ty,
                   forbidden,
                   env,
                   destr,
                   %{st_t | arena_cur: cur0}
                 ) do
            st2 = %{st_f | arena_cur: max(st_t.arena_cur, st_f.arena_cur)}

            lines =
              case {tl, fl} do
                {[], []} ->
                  sl

                {_, []} ->
                  sl ++ ["if (#{se}) {"] ++ indent(tl) ++ ["}"]

                {[], _} ->
                  sl ++ ["if (!(#{se})) {"] ++ indent(fl) ++ ["}"]

                {_, _} ->
                  sl ++ ["if (#{se}) {"] ++ indent(tl) ++ ["} else {"] ++ indent(fl) ++ ["}"]
              end

            {:ok, lines, st2}
          end
        else
          _ -> :not_mut
        end

      {:mnat, scrut, _mv, _mot, zbody, pred_name, sbody} ->
        with {:ok, sl, se, sty, st} <- compile_expr(scrut, env, :nat, st, nil),
             true <- nat_ty?(sty) do
          cur0 = st.arena_cur

          case collect_mnat_chain(zbody, pred_name, sbody, 0, []) do
            {:ok, cases, default_body} ->
              compiled_cases =
                Enum.reduce_while(cases, {:ok, [], cur0, st}, fn {k, cbody},
                                                                 {:ok, acc, max_c, st_a} ->
                  case compile_mut_expr(
                         cbody,
                         target_var,
                         dst_expr,
                         target_ty,
                         forbidden,
                         env,
                         destr,
                         %{st_a | arena_cur: cur0}
                       ) do
                    {:ok, cl, st_a} ->
                      {:cont, {:ok, acc ++ [{k, cl}], max(max_c, st_a.arena_cur), st_a}}

                    other ->
                      {:halt, other}
                  end
                end)

              with {:ok, cblocks, max_c, st} <- compiled_cases,
                   {:ok, dl, st} <-
                     compile_mut_expr(
                       default_body,
                       target_var,
                       dst_expr,
                       target_ty,
                       forbidden,
                       env,
                       destr,
                       %{st | arena_cur: cur0}
                     ) do
                {ntmp, st} = fresh_tmp("nat", st)
                st = %{st | arena_cur: max(max_c, st.arena_cur)}

                case_lines =
                  Enum.flat_map(cblocks, fn {k, blk} ->
                    ["case #{k}u: {"] ++ indent(blk) ++ ["}"]
                  end) ++ ["default: {"] ++ indent(dl) ++ ["}"]

                {:ok,
                 sl ++
                   ["let #{ntmp}: u32 = #{se};", "switch (#{ntmp}) {"] ++
                   indent(case_lines) ++ ["}"], st}
              end

            :no ->
              if pred_name == target_var or MapSet.member?(forbidden, pred_name) do
                :not_mut
              else
                sb = nat_bound(sty)
                pred_b = max(sb - 1, 0)
                {ntmp, st} = fresh_tmp("nat", st)
                {pvar, st} = fresh_tmp(safe_ident(pred_name), st)
                env_suc = Map.put(env, pred_name, {:val, pvar, {:nat, pred_b}})

                with {:ok, zl, st_z} <-
                       compile_mut_expr(
                         zbody,
                         target_var,
                         dst_expr,
                         target_ty,
                         forbidden,
                         env,
                         destr,
                         st
                       ),
                     {:ok, sl2, st_s} <-
                       compile_mut_expr(
                         sbody,
                         target_var,
                         dst_expr,
                         target_ty,
                         forbidden,
                         env_suc,
                         destr,
                         %{st_z | arena_cur: cur0}
                       ) do
                  st2 = %{st_s | arena_cur: max(st_z.arena_cur, st_s.arena_cur)}

                  lines =
                    sl ++
                      ["let #{ntmp}: u32 = #{se};", "if ((#{ntmp} == 0u)) {"] ++
                      indent(zl) ++
                      ["} else {"] ++
                      indent(["let #{pvar}: u32 = (#{ntmp} - 1u);"] ++ sl2) ++
                      ["}"]

                  {:ok, lines, st2}
                end
              end
          end
        else
          _ -> :not_mut
        end

      {:mdata, scrut, _mv, _mot, branches} ->
        if unwrap_ann(scrut) == {:var, target_var} and destr == nil do
          case {target_ty, branches} do
            {{:struct, _dn, cname, fields}, [{cname, binders, mbody}]} ->
              %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)

              with {:ok, live_binders} <-
                     extract_live_binders(binders, ctor_live_mask(ctor), fields),
                   false <- mentions_var?(target_var, mbody) do
                offsets = struct_field_offsets(fields)

                env2 =
                  Enum.zip(live_binders, offsets)
                  |> Enum.reduce(env, fn {bname, {_idx, _fn, fty, off}}, acc ->
                    if bname == "_" or not mentions_var?(bname, mbody),
                      do: acc,
                      else: Map.put(acc, bname, {:arena_field, dst_expr, off, fty})
                  end)

                new_destr = %{
                  cname: cname,
                  fields: fields,
                  offsets: offsets,
                  binders: live_binders
                }

                compile_mut_expr(
                  mbody,
                  target_var,
                  dst_expr,
                  target_ty,
                  MapSet.put(forbidden, target_var),
                  env2,
                  new_destr,
                  st
                )
              else
                _ -> :not_mut
              end

            _ ->
              :not_mut
          end
        else
          # Matching a different scrutinee (e.g., ep, lim, pointJacW result)
          with {:ok, sl, se, sty, st} <- compile_expr(scrut, env, nil, st, nil) do
            case sty do
              {:struct, _dn, cname, fields} ->
                case Enum.find(branches, fn {c, _, _} -> c == cname end) do
                  {_, binders, mbody} ->
                    %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)
                    live_mask = ctor_live_mask(ctor)

                    with {:ok, live_binders} <- extract_live_binders(binders, live_mask, fields),
                         false <- target_var in live_binders,
                         false <- Enum.any?(live_binders, &MapSet.member?(forbidden, &1)) do
                      cond do
                        arena_ty?(sty) ->
                          {dtmp, decl_lines, st} =
                            if Regex.match?(~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, se) do
                              {se, [], st}
                            else
                              {v, st} = fresh_tmp("d", st)
                              {v, ["let #{v}: u32 = #{se};"], st}
                            end

                          offsets = struct_field_offsets(fields)

                          env2 =
                            Enum.zip(live_binders, offsets)
                            |> Enum.reduce(env, fn {bname, {_idx, _fn, fty, off}}, acc ->
                              if bname == "_" or not mentions_var?(bname, mbody),
                                do: acc,
                                else: Map.put(acc, bname, {:arena_field, dtmp, off, fty})
                            end)

                          with {:ok, bl, st} <-
                                 compile_mut_expr(
                                   mbody,
                                   target_var,
                                   dst_expr,
                                   target_ty,
                                   forbidden,
                                   env2,
                                   destr,
                                   st
                                 ) do
                            {:ok, sl ++ decl_lines ++ bl, st}
                          end

                        large_struct_ty?(sty) ->
                          {dtmp, st} = fresh_tmp("d", st)
                          st = register_type(sty, st)
                          decl = "var #{dtmp}: #{wgsl_ty(sty, st)} = #{se};"

                          with {:ok, bind_lines, env2, st} <-
                                 bind_struct_fields_ref(
                                   :var_val,
                                   dtmp,
                                   dtmp,
                                   binders,
                                   live_mask,
                                   fields,
                                   mbody,
                                   env,
                                   st
                                 ),
                               {:ok, bl, st} <-
                                 compile_mut_expr(
                                   mbody,
                                   target_var,
                                   dst_expr,
                                   target_ty,
                                   forbidden,
                                   env2,
                                   destr,
                                   st
                                 ) do
                            {:ok, sl ++ [decl] ++ bind_lines ++ bl, st}
                          end

                        true ->
                          {dtmp, st} = fresh_tmp("d", st)

                          with {:ok, bind_lines, env2, st} <-
                                 bind_struct_fields(
                                   dtmp,
                                   binders,
                                   live_mask,
                                   fields,
                                   mbody,
                                   env,
                                   st
                                 ),
                               {:ok, bl, st} <-
                                 compile_mut_expr(
                                   mbody,
                                   target_var,
                                   dst_expr,
                                   target_ty,
                                   forbidden,
                                   env2,
                                   destr,
                                   st
                                 ) do
                            {:ok, sl ++ ["let #{dtmp} = #{se};"] ++ bind_lines ++ bl, st}
                          end
                      end
                    else
                      _ -> :not_mut
                    end

                  nil ->
                    :not_mut
                end

              _ ->
                :not_mut
            end
          else
            _ -> :not_mut
          end
        end

      {:app, _, _} = app ->
        case collect_apps(app, []) do
          {{:lam, _, _, _, _} = lam, args} ->
            with {:ok, binds, body} <- peel_lams(lam, args, []),
                 false <-
                   Enum.any?(binds, fn {_q, _ty, bn, _a} ->
                     bn == target_var or MapSet.member?(forbidden, bn)
                   end) do
              eval_res =
                Enum.reduce_while(binds, {:ok, [], [], st}, fn {qty, ty_ast, bname, arg_ast},
                                                               {:ok, lines, vals, st_acc} ->
                  if erased_qty?(qty) do
                    {:cont, {:ok, lines, vals, st_acc}}
                  else
                    with {:ok, bty} <- resolve_ty(ty_ast, st_acc.ctx),
                         {:ok, al, ae, aty, st_acc} <-
                           compile_expr(arg_ast, env, bty, st_acc, nil),
                         :ok <- check_type_compat(aty, bty) do
                      st_acc = register_type(bty, st_acc)
                      {v, st_acc} = fresh_tmp(safe_ident(bname), st_acc)

                      if large_struct_ty?(bty) do
                        line = "var #{v}: #{wgsl_ty(bty, st_acc)} = #{ae};"

                        {:cont,
                         {:ok, lines ++ al ++ [line], vals ++ [{bname, {:var_val, v, bty}}],
                          st_acc}}
                      else
                        bound_ty = if bty == :nat, do: aty, else: bty
                        line = "let #{v}: #{val_wgsl_ty(bty, st_acc)} = #{ae};"

                        {:cont,
                         {:ok, lines ++ al ++ [line], vals ++ [{bname, {:val, v, bound_ty}}],
                          st_acc}}
                      end
                    else
                      _ -> {:halt, :not_mut}
                    end
                  end
                end)

              with {:ok, arg_lines, bound, st} <- eval_res do
                env2 =
                  Enum.reduce(bound, env, fn {bname, binding}, acc ->
                    if bname == "_", do: acc, else: Map.put(acc, bname, binding)
                  end)

                with {:ok, bl, st} <-
                       compile_mut_expr(
                         body,
                         target_var,
                         dst_expr,
                         target_ty,
                         forbidden,
                         env2,
                         destr,
                         st
                       ) do
                  {:ok, arg_lines ++ bl, st}
                end
              end
            else
              _ -> :not_mut
            end

          {{hk, fname}, raw_args} when hk in [:var, :def] ->
            cond do
              hk == :var and Map.has_key?(env, fname) ->
                :not_mut

              destr != nil and match_destr_ctor(fname, raw_args, destr.cname, st) != :no ->
                {:ok, live_args} = match_destr_ctor(fname, raw_args, destr.cname, st)

                if length(live_args) != length(destr.binders) do
                  :not_mut
                else
                  all_binders = Enum.reject(destr.binders, &(&1 == "_"))

                  Enum.zip([live_args, destr.binders, destr.offsets])
                  |> Enum.reduce_while({:ok, [], st}, fn {farg, bname, {_idx, _fn, fty, off}},
                                                         {:ok, lacc, st_a} ->
                    siblings =
                      all_binders
                      |> Enum.reject(&(&1 == bname))
                      |> MapSet.new()
                      |> MapSet.union(forbidden)

                    if Enum.any?(siblings, &mentions_var?(&1, farg)) do
                      {:halt, :not_mut}
                    else
                      fdst = arena_addr(dst_expr, off)

                      cond do
                        bname != "_" and unwrap_ann(farg) == {:var, bname} ->
                          {:cont, {:ok, lacc, st_a}}

                        arena_ty?(fty) ->
                          if bname == "_" do
                            {:halt, :not_mut}
                          else
                            case compile_mut_expr(
                                   farg,
                                   bname,
                                   fdst,
                                   fty,
                                   siblings,
                                   env,
                                   nil,
                                   st_a
                                 ) do
                              {:ok, fl, st_b} -> {:cont, {:ok, lacc ++ fl, st_b}}
                              other -> {:halt, other}
                            end
                          end

                        true ->
                          with {:ok, al, ae, aty, st_b} <- compile_expr(farg, env, fty, st_a, nil),
                               :ok <- check_type_compat(aty, fty) do
                            {sl, st_b} = emit_arena_store_lines(fdst, ae, fty, st_b)
                            {:cont, {:ok, lacc ++ al ++ sl, st_b}}
                          else
                            _ -> {:halt, :not_mut}
                          end
                      end
                    end
                  end)
                end

              true ->
                # 1) Try nested setFn(target, idx, mutFn(getFn(target, idx), ...))
                nested_res =
                  with {:ok, spec} <- detect_arena_update_fn(fname, st),
                       true <- spec.struct_ty == target_ty,
                       true <- length(raw_args) == length(spec.live_mask),
                       live_args <- filter_live(raw_args, spec.live_mask),
                       true <- length(live_args) == spec.arity,
                       {:var, ^target_var} <- unwrap_ann(Enum.at(live_args, spec.t_idx)),
                       idx_arg <- Enum.at(live_args, spec.i_idx),
                       val_arg <- Enum.at(live_args, spec.v_idx),
                       true <- arena_ty?(spec.elem_ty),
                       {:ok, il, ie, ity, st1} <- compile_expr(idx_arg, env, :nat, st, nil),
                       true <- nat_ty?(ity) do
                    {iv, st1} = fresh_tmp("ui", st1)
                    idx_eval = il ++ ["let #{iv}: u32 = #{ie};"]

                    {off_lines, off_expr, st1} =
                      arena_offset_lines_and_expr(
                        iv,
                        spec.cases,
                        spec.case_offs,
                        spec.def_off,
                        st1
                      )

                    sub_ptr = "(#{dst_expr} + #{off_expr})"
                    forb = MapSet.put(forbidden, target_var)

                    case try_compile_mut_call_on_target(
                           val_arg,
                           fn a ->
                             match_arena_get_call(a, target_var, spec, idx_arg, env, st1) == :ok
                           end,
                           sub_ptr,
                           spec.elem_ty,
                           forb,
                           env,
                           st1
                         ) do
                      {:ok, mls, mcall, st2} ->
                        {:ok, idx_eval ++ mls ++ off_lines ++ [mcall], st2}

                      :no ->
                        :no
                    end
                  else
                    _ -> :no
                  end

                case nested_res do
                  {:ok, lines, st2} ->
                    {:ok, lines, st2}

                  :no ->
                    # 2) Direct call to a mut function on target_var
                    forb = MapSet.put(forbidden, target_var)

                    case try_compile_mut_call_on_target(
                           app,
                           fn a -> unwrap_ann(a) == {:var, target_var} end,
                           dst_expr,
                           target_ty,
                           forb,
                           env,
                           st
                         ) do
                      {:ok, mls, mcall, st2} -> {:ok, mls ++ [mcall], st2}
                      :no -> :not_mut
                    end
                end
            end

          _ ->
            :not_mut
        end

      _ ->
        :not_mut
    end
  end

  defp match_destr_ctor(fname, raw_args, cname, st) do
    cond do
      fname == cname ->
        %{ctor: ctor} = Map.fetch!(st.ctx.ctors, cname)
        qtys = pi_qtys(ctor.type)

        if length(raw_args) == length(qtys) do
          {:ok, filter_live(raw_args, Enum.map(qtys, &(not erased_qty?(&1))))}
        else
          :no
        end

      Map.has_key?(st.ctx.runs, fname) ->
        case detect_ctor_wrapper(fname, st) do
          {:ok, ^cname, live_mask} when length(raw_args) == length(live_mask) ->
            {:ok, filter_live(raw_args, live_mask)}

          _ ->
            :no
        end

      true ->
        :no
    end
  end

  defp compile_mut_tail_loop_fn(
         name,
         wgsl_name,
         live_params,
         live_mask,
         ret_ty,
         mut_idx,
         body,
         param_bounds,
         st
       ) do
    case find_loop_nat_param(live_params, body) do
      {:ok, rem_idx} ->
        invariant_set = find_invariant_params(name, live_params, live_mask, rem_idx, body)
        b_rem = Map.get(param_bounds, rem_idx, @u32_max)

        step_counter_indices =
          find_step_counter_params(
            name,
            live_params,
            live_mask,
            rem_idx,
            invariant_set,
            body,
            st.ctx.nat_prims
          )

        {sig_parts, var_inits, tparams, env, step_counters, st} =
          live_params
          |> Enum.with_index()
          |> Enum.reduce({[], [], [], %{}, %{}, st}, fn {{pname, pty}, i},
                                                        {sp, vi, tp, eacc, sc_acc, st_a} ->
            vin = "pin#{i}_#{safe_ident(pname)}"
            vmut = "p#{i}_#{safe_ident(pname)}"
            is_arena = arena_ty?(pty)
            is_ptr = large_struct_ty?(pty)
            ty_s = val_wgsl_ty(pty, st_a)
            sig = if is_ptr, do: "#{vin}: ptr<function, #{ty_s}>", else: "#{vin}: #{ty_s}"

            cond do
              i == mut_idx ->
                {
                  sp ++ [sig],
                  vi,
                  tp ++ [{:mut_arena, pname, vin, pty}],
                  Map.put(eacc, pname, {:val, vin, pty}),
                  sc_acc,
                  st_a
                }

              MapSet.member?(invariant_set, i) ->
                bound_pty =
                  if pty == :nat, do: {:nat, Map.get(param_bounds, i, @u32_max)}, else: pty

                binding = if is_ptr, do: {:ptr, vin, vin, pty}, else: {:val, vin, bound_pty}

                {
                  sp ++ [sig],
                  vi,
                  tp ++ [{:invariant, vin, pty}],
                  Map.put(eacc, pname, binding),
                  sc_acc,
                  st_a
                }

              is_arena ->
                w = type_words(pty)
                st_a = arena_note_alloc(st_a, w)

                slot_inits = [
                  "let #{vmut}: u32 = muro_a_alloc(#{w}u);",
                  "muro_a_copy(#{vmut}, #{vin}, #{w}u);"
                ]

                {
                  sp ++ [sig],
                  vi ++ slot_inits,
                  tp ++ [{:mut_arena, pname, vmut, pty}],
                  Map.put(eacc, pname, {:val, vmut, pty}),
                  sc_acc,
                  st_a
                }

              true ->
                init_rhs = if is_ptr, do: "(*#{vin})", else: vin

                {bound_pty, sc_acc2} =
                  cond do
                    i == rem_idx ->
                      {{:nat, b_rem}, sc_acc}

                    pty == :nat and MapSet.member?(step_counter_indices, i) ->
                      b_i = Map.get(param_bounds, i, @u32_max)
                      sum = b_i + b_rem

                      if sum <= @u32_max do
                        suc_bound = if b_rem > 0, do: sum - 1, else: b_i
                        {{:nat, sum}, Map.put(sc_acc, pname, {vmut, suc_bound})}
                      else
                        {{:nat, @u32_max}, sc_acc}
                      end

                    pty == :nat ->
                      {{:nat, @u32_max}, sc_acc}

                    true ->
                      {pty, sc_acc}
                  end

                binding = if is_ptr, do: {:var_val, vmut, pty}, else: {:val, vmut, bound_pty}

                {
                  sp ++ [sig],
                  vi ++ ["var #{vmut}: #{ty_s} = #{init_rhs};"],
                  tp ++ [{:mut, vmut, pty}],
                  Map.put(eacc, pname, binding),
                  sc_acc2,
                  st_a
                }
            end
          end)

        slot_words = st.arena_cur
        {:mut, rem_var, :nat} = Enum.at(tparams, rem_idx)

        tail = %{
          name: name,
          params: tparams,
          rem_idx: rem_idx,
          rem_var: rem_var,
          pred_var: nil,
          live_mask: live_mask,
          step_counters: step_counters,
          mut_target: true
        }

        with {:ok, bl, be, bty, st} <- compile_expr(body, env, ret_ty, st, tail),
             :ok <- if(bty == :tail, do: :ok, else: check_type_compat(bty, ret_ty)) do
          fn_arena_peak = st.arena_peak
          needs_fn_sp = fn_arena_peak > 0
          needs_loop_sp = fn_arena_peak > slot_words
          raw_loop_body = finish_tail_branch(bl, be, tail)

          loop_body =
            if needs_loop_sp do
              Enum.map(
                raw_loop_body,
                &String.replace(&1, @loop_sp_reset_marker, "muro_sp = _muro_loop_sp;")
              )
            else
              Enum.reject(raw_loop_body, &String.contains?(&1, @loop_sp_reset_marker))
            end

          sp_save = if needs_fn_sp, do: ["let _muro_fn_sp: u32 = muro_sp;"], else: []
          loop_sp_save = if needs_loop_sp, do: ["let _muro_loop_sp: u32 = muro_sp;"], else: []
          sp_restore = if needs_fn_sp, do: ["muro_sp = _muro_fn_sp;"], else: []

          lines =
            sp_save ++
              var_inits ++
              loop_sp_save ++
              ["loop {"] ++
              indent(loop_body) ++
              ["}"] ++
              sp_restore

          src = """
          fn #{wgsl_name}(#{Enum.join(sig_parts, ", ")}) {
          #{Enum.map_join(lines, "\n", &"    #{&1}")}
          }
          """

          {:ok, src, ret_ty, fn_arena_peak, %{st | arena_used: true}}
        end

      :error ->
        {:error, "recursion is outside the U32 fragment"}
    end
  end

  defp arena_fn_exit_lines(ret_ty, fn_arena_peak, ret_expr) do
    cond do
      fn_arena_peak == 0 ->
        ["return #{ret_expr};"]

      arena_ty?(ret_ty) ->
        w = type_words(ret_ty)

        [
          "if (#{ret_expr} < _muro_fn_sp) {",
          "    muro_sp = _muro_fn_sp;",
          "    return #{ret_expr};",
          "} else {",
          "    muro_a_copy(_muro_fn_sp, #{ret_expr}, #{w}u);",
          "    muro_sp = _muro_fn_sp + #{w}u;",
          "    return _muro_fn_sp;",
          "}"
        ]

      true ->
        ["muro_sp = _muro_fn_sp;", "return #{ret_expr};"]
    end
  end

  defp compile_plain_fn(_name, wgsl_name, live_params, _live_mask, ret_ty, body, param_bounds, st) do
    {sig_parts, env} =
      live_params
      |> Enum.with_index()
      |> Enum.reduce({[], %{}}, fn {{pname, pty}, i}, {parts, eacc} ->
        v = "p#{i}_#{safe_ident(pname)}"

        if large_struct_ty?(pty) do
          {parts ++ ["#{v}: ptr<function, #{wgsl_ty(pty, st)}>"],
           Map.put(eacc, pname, {:ptr, v, v, pty})}
        else
          bound_pty = if pty == :nat, do: {:nat, Map.get(param_bounds, i, @u32_max)}, else: pty
          {parts ++ ["#{v}: #{val_wgsl_ty(pty, st)}"], Map.put(eacc, pname, {:val, v, bound_pty})}
        end
      end)

    with {:ok, bl, be, bty, st} <- compile_expr(body, env, ret_ty, st, :ret_var),
         :ok <- check_type_compat(bty, ret_ty) do
      fn_arena_peak =
        if st.arena_peak > 0 and arena_ty?(ret_ty) do
          max(st.arena_peak, type_words(ret_ty))
        else
          st.arena_peak
        end

      needs_fn_compact =
        fn_arena_peak > 0 and
          not (arena_ty?(ret_ty) and fn_arena_peak == type_words(ret_ty))

      sp_save = if needs_fn_compact, do: ["let _muro_fn_sp: u32 = muro_sp;"], else: []

      lines =
        case be do
          :tail_done ->
            sp_save ++
              ["var _muro_ret: #{val_wgsl_ty(ret_ty, st)};"] ++
              bl ++
              arena_fn_exit_lines(
                ret_ty,
                if(needs_fn_compact, do: fn_arena_peak, else: 0),
                "_muro_ret"
              )

          _ when needs_fn_compact ->
            sp_save ++
              bl ++
              ["let _muro_ret: #{val_wgsl_ty(ret_ty, st)} = #{be};"] ++
              arena_fn_exit_lines(ret_ty, fn_arena_peak, "_muro_ret")

          _ ->
            bl ++ ["return #{be};"]
        end

      src = """
      fn #{wgsl_name}(#{Enum.join(sig_parts, ", ")}) -> #{val_wgsl_ty(ret_ty, st)} {
      #{Enum.map_join(lines, "\n", &"    #{&1}")}
      }
      """

      ret_ty_bounded = if ret_ty == :nat and nat_ty?(bty), do: bty, else: ret_ty
      {:ok, src, ret_ty_bounded, fn_arena_peak, st}
    end
  end

  defp compile_tail_loop_fn(
         name,
         wgsl_name,
         live_params,
         live_mask,
         ret_ty,
         body,
         param_bounds,
         st
       ) do
    # Find the Nat parameter scrutinized by a top-level (or outer) mnat.
    case find_loop_nat_param(live_params, body) do
      {:ok, rem_idx} ->
        invariant_set = find_invariant_params(name, live_params, live_mask, rem_idx, body)
        b_rem = Map.get(param_bounds, rem_idx, @u32_max)

        step_counter_indices =
          find_step_counter_params(
            name,
            live_params,
            live_mask,
            rem_idx,
            invariant_set,
            body,
            st.ctx.nat_prims
          )

        {sig_parts, var_inits, tparams, env, step_counters, st} =
          live_params
          |> Enum.with_index()
          |> Enum.reduce({[], [], [], %{}, %{}, st}, fn {{pname, pty}, i},
                                                        {sp, vi, tp, eacc, sc_acc, st_a} ->
            vin = "pin#{i}_#{safe_ident(pname)}"
            vmut = "p#{i}_#{safe_ident(pname)}"
            is_arena = arena_ty?(pty)
            is_ptr = large_struct_ty?(pty)
            ty_s = val_wgsl_ty(pty, st_a)
            sig = if is_ptr, do: "#{vin}: ptr<function, #{ty_s}>", else: "#{vin}: #{ty_s}"

            if MapSet.member?(invariant_set, i) do
              bound_pty =
                if pty == :nat, do: {:nat, Map.get(param_bounds, i, @u32_max)}, else: pty

              binding = if is_ptr, do: {:ptr, vin, vin, pty}, else: {:val, vin, bound_pty}

              {
                sp ++ [sig],
                vi,
                tp ++ [{:invariant, vin, pty}],
                Map.put(eacc, pname, binding),
                sc_acc,
                st_a
              }
            else
              if is_arena do
                w = type_words(pty)
                st_a = arena_note_alloc(st_a, w)

                slot_inits = [
                  "let #{vmut}: u32 = muro_a_alloc(#{w}u);",
                  "muro_a_copy(#{vmut}, #{vin}, #{w}u);"
                ]

                {
                  sp ++ [sig],
                  vi ++ slot_inits,
                  tp ++ [{:mut_arena, pname, vmut, pty}],
                  Map.put(eacc, pname, {:val, vmut, pty}),
                  sc_acc,
                  st_a
                }
              else
                init_rhs = if is_ptr, do: "(*#{vin})", else: vin

                {bound_pty, sc_acc2} =
                  cond do
                    i == rem_idx ->
                      {{:nat, b_rem}, sc_acc}

                    pty == :nat and MapSet.member?(step_counter_indices, i) ->
                      b_i = Map.get(param_bounds, i, @u32_max)
                      sum = b_i + b_rem

                      if sum <= @u32_max do
                        suc_bound = if b_rem > 0, do: sum - 1, else: b_i
                        {{:nat, sum}, Map.put(sc_acc, pname, {vmut, suc_bound})}
                      else
                        {{:nat, @u32_max}, sc_acc}
                      end

                    pty == :nat ->
                      {{:nat, @u32_max}, sc_acc}

                    true ->
                      {pty, sc_acc}
                  end

                binding = if is_ptr, do: {:var_val, vmut, pty}, else: {:val, vmut, bound_pty}

                {
                  sp ++ [sig],
                  vi ++ ["var #{vmut}: #{ty_s} = #{init_rhs};"],
                  tp ++ [{:mut, vmut, pty}],
                  Map.put(eacc, pname, binding),
                  sc_acc2,
                  st_a
                }
              end
            end
          end)

        slot_words = st.arena_cur
        {:mut, rem_var, :nat} = Enum.at(tparams, rem_idx)

        tail = %{
          name: name,
          params: tparams,
          rem_idx: rem_idx,
          rem_var: rem_var,
          pred_var: nil,
          live_mask: live_mask,
          step_counters: step_counters
        }

        with {:ok, bl, be, bty, st} <- compile_expr(body, env, ret_ty, st, tail),
             :ok <- if(bty == :tail, do: :ok, else: check_type_compat(bty, ret_ty)) do
          fn_arena_peak =
            if st.arena_peak > 0 and arena_ty?(ret_ty) do
              max(st.arena_peak, type_words(ret_ty))
            else
              st.arena_peak
            end

          needs_fn_compact =
            fn_arena_peak > 0 and
              not (arena_ty?(ret_ty) and fn_arena_peak == type_words(ret_ty))

          needs_loop_sp = st.arena_peak > slot_words

          raw_loop_body = finish_tail_branch(bl, be, tail)

          loop_body =
            if needs_loop_sp do
              Enum.map(
                raw_loop_body,
                &String.replace(&1, @loop_sp_reset_marker, "muro_sp = _muro_loop_sp;")
              )
            else
              Enum.reject(raw_loop_body, &String.contains?(&1, @loop_sp_reset_marker))
            end

          sp_save = if needs_fn_compact, do: ["let _muro_fn_sp: u32 = muro_sp;"], else: []
          loop_sp_save = if needs_loop_sp, do: ["let _muro_loop_sp: u32 = muro_sp;"], else: []

          lines =
            sp_save ++
              var_inits ++
              loop_sp_save ++
              ["var _muro_ret: #{val_wgsl_ty(ret_ty, st)};", "loop {"] ++
              indent(loop_body) ++
              ["}"] ++
              arena_fn_exit_lines(
                ret_ty,
                if(needs_fn_compact, do: fn_arena_peak, else: 0),
                "_muro_ret"
              )

          src = """
          fn #{wgsl_name}(#{Enum.join(sig_parts, ", ")}) -> #{val_wgsl_ty(ret_ty, st)} {
          #{Enum.map_join(lines, "\n", &"    #{&1}")}
          }
          """

          ret_ty_bounded = if ret_ty == :nat and nat_ty?(bty), do: bty, else: ret_ty
          {:ok, src, ret_ty_bounded, fn_arena_peak, st}
        end

      :error ->
        {:error, "recursion is outside the U32 fragment"}
    end
  end

  defp find_step_counter_params(
         fn_name,
         live_params,
         live_mask,
         rem_idx,
         invariant_set,
         body,
         nat_prims
       ) do
    calls = collect_self_calls(fn_name, body, MapSet.new())

    if calls == [] do
      MapSet.new()
    else
      live_params
      |> Enum.with_index()
      |> Enum.reduce(MapSet.new(), fn {{pname, pty}, i}, acc ->
        if pty == :nat and i != rem_idx and not MapSet.member?(invariant_set, i) and
             Enum.all?(calls, fn {raw_args, shadowed} ->
               not MapSet.member?(shadowed, pname) and
                 step_by_at_most_one?(
                   Enum.at(filter_live(raw_args, live_mask), i),
                   pname,
                   nat_prims
                 )
             end) do
          MapSet.put(acc, i)
        else
          acc
        end
      end)
    end
  end

  defp step_by_at_most_one?(arg, pname, nat_prims) do
    case unwrap_ann(arg) do
      {:var, ^pname} ->
        true

      {:su, inner} ->
        match?({:var, ^pname}, unwrap_ann(inner))

      {:app, {:app, head, a}, b} ->
        case head do
          {:var, hname} ->
            Map.get(nat_prims, hname) == :plus and plus_one_of?(a, b, pname)

          {:def, hname} ->
            Map.get(nat_prims, hname) == :plus and plus_one_of?(a, b, pname)

          _ ->
            false
        end

      _ ->
        false
    end
  end

  defp plus_one_of?(a, b, pname) do
    (match?({:var, ^pname}, unwrap_ann(a)) and nat_closed(unwrap_ann(b)) in [{:ok, 0}, {:ok, 1}]) or
      (match?({:var, ^pname}, unwrap_ann(b)) and nat_closed(unwrap_ann(a)) in [{:ok, 0}, {:ok, 1}])
  end

  defp unwrap_ann({:ann, e, _}), do: unwrap_ann(e)
  defp unwrap_ann(e), do: e

  defp find_invariant_params(fn_name, live_params, live_mask, rem_idx, body) do
    calls = collect_self_calls(fn_name, body, MapSet.new())

    if calls == [] do
      MapSet.new()
    else
      live_params
      |> Enum.with_index()
      |> Enum.reduce(MapSet.new(), fn {{pname, _pty}, i}, acc ->
        if i != rem_idx and
             Enum.all?(calls, fn {raw_args, shadowed} ->
               not MapSet.member?(shadowed, pname) and
                 case Enum.at(filter_live(raw_args, live_mask), i) do
                   {:var, ^pname} -> true
                   {:ann, {:var, ^pname}, _} -> true
                   _ -> false
                 end
             end) do
          MapSet.put(acc, i)
        else
          acc
        end
      end)
    end
  end

  defp collect_self_calls(fn_name, {:app, _, _} = app, shadowed) do
    case collect_apps(app, []) do
      {{:var, ^fn_name}, args} ->
        self_call = if MapSet.member?(shadowed, fn_name), do: [], else: [{args, shadowed}]
        self_call ++ Enum.flat_map(args, &collect_self_calls(fn_name, &1, shadowed))

      {{:def, ^fn_name}, args} ->
        [{args, shadowed} | Enum.flat_map(args, &collect_self_calls(fn_name, &1, shadowed))]

      {head, args} ->
        collect_self_calls(fn_name, head, shadowed) ++
          Enum.flat_map(args, &collect_self_calls(fn_name, &1, shadowed))
    end
  end

  defp collect_self_calls(fn_name, {:ann, e, _ty}, shadowed),
    do: collect_self_calls(fn_name, e, shadowed)

  defp collect_self_calls(fn_name, {:munit, s, _, _, body}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++ collect_self_calls(fn_name, body, shadowed)
  end

  defp collect_self_calls(fn_name, {:lam, _, ty, bname, body}, shadowed) do
    collect_self_calls(fn_name, ty, shadowed) ++
      collect_self_calls(fn_name, body, MapSet.put(shadowed, bname))
  end

  defp collect_self_calls(fn_name, {:letp, s, a, b, body}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++
      collect_self_calls(fn_name, body, shadowed |> MapSet.put(a) |> MapSet.put(b))
  end

  defp collect_self_calls(fn_name, {:mnat, s, _, _, zb, pn, sb}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++
      collect_self_calls(fn_name, zb, shadowed) ++
      collect_self_calls(fn_name, sb, MapSet.put(shadowed, pn))
  end

  defp collect_self_calls(fn_name, {:mdata, s, _, _, branches}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++
      Enum.flat_map(branches, fn {_c, bs, b} ->
        collect_self_calls(fn_name, b, Enum.reduce(bs, shadowed, &MapSet.put(&2, &1)))
      end)
  end

  defp collect_self_calls(fn_name, {:mopt, s, _, _, branches}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++
      Enum.flat_map(branches, fn {_c, bs, b} ->
        collect_self_calls(fn_name, b, Enum.reduce(bs, shadowed, &MapSet.put(&2, &1)))
      end)
  end

  defp collect_self_calls(fn_name, {:mwbool, s, _, _, branches}, shadowed) do
    collect_self_calls(fn_name, s, shadowed) ++
      Enum.flat_map(branches, fn {_c, _bs, b} -> collect_self_calls(fn_name, b, shadowed) end)
  end

  defp collect_self_calls(fn_name, t, shadowed) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.flat_map(&collect_self_calls(fn_name, &1, shadowed))
  end

  defp collect_self_calls(fn_name, t, shadowed) when is_list(t) do
    Enum.flat_map(t, &collect_self_calls(fn_name, &1, shadowed))
  end

  defp collect_self_calls(_, _, _), do: []

  defp find_loop_nat_param(live_params, body) do
    nat_indices =
      live_params
      |> Enum.with_index()
      |> Enum.filter(fn {{_pn, pty}, _i} -> pty == :nat end)

    case scrutinised_nat_var(body) do
      {:ok, vname} ->
        case Enum.find(nat_indices, fn {{pn, :nat}, _i} -> pn == vname end) do
          {_, idx} -> {:ok, idx}
          nil -> :error
        end

      :error ->
        :error
    end
  end

  defp scrutinised_nat_var({:mnat, {:var, vname}, _, _, _, _, _}), do: {:ok, vname}
  defp scrutinised_nat_var({:mdata, _, _, _, [{_, _, b}]}), do: scrutinised_nat_var(b)
  defp scrutinised_nat_var({:letp, _, _, _, b}), do: scrutinised_nat_var(b)
  defp scrutinised_nat_var({:ann, e, _}), do: scrutinised_nat_var(e)
  defp scrutinised_nat_var(_), do: :error

  defp resolve_live_params(lam_params, pi_params, ctx) do
    lam_params
    |> Enum.zip(pi_params)
    |> Enum.reduce_while({:ok, []}, fn {{_lq, _lty, lname}, {pq, pty, _pname}}, {:ok, acc} ->
      if erased_qty?(pq) do
        {:cont, {:ok, acc}}
      else
        case resolve_ty(pty, ctx) do
          {:ok, rty} -> {:cont, {:ok, acc ++ [{lname, rty}]}}
          {:error, _} = err -> {:halt, err}
        end
      end
    end)
  end

  defp fn_defs(st) do
    st.fn_order
    |> Enum.map_join("\n", fn key -> Map.fetch!(st.fns, key).src end)
  end

  # ---------------------------------------------------------------------
  # Word Operators (U8, U32, U64, I64)
  # ---------------------------------------------------------------------

  defp emit_word_lit(:u8, n, st), do: {:ok, [], "#{rem(n, 256)}u", :u8, st}
  defp emit_word_lit(:u32, n, st), do: {:ok, [], "#{rem(n, 4_294_967_296)}u", :u32, st}

  defp emit_word_lit(k, n, st) when k in [:u64, :i64] do
    r = Muro.Word.residue(k, n)
    lo = Bitwise.band(r, 0xFFFF_FFFF)
    hi = Bitwise.bsr(r, 32)
    {:ok, [], "MuroU64(#{lo}u, #{hi}u)", k, %{st | used_u64: true}}
  end

  defp emit_cast(k, k, ls, ex, st), do: {:ok, ls, ex, k, st}

  defp emit_cast(src, :u8, ls, ex, st) when src in [:u32, :u8],
    do: {:ok, ls, "(#{ex} & 255u)", :u8, st}

  defp emit_cast(src, :u8, ls, ex, st) when src in [:u64, :i64],
    do: {:ok, ls, "((#{ex}).lo & 255u)", :u8, st}

  defp emit_cast(:u8, :u32, ls, ex, st), do: {:ok, ls, "(#{ex} & 255u)", :u32, st}

  defp emit_cast(src, :u32, ls, ex, st) when src in [:u64, :i64],
    do: {:ok, ls, "(#{ex}).lo", :u32, st}

  defp emit_cast(:u8, dst, ls, ex, st) when dst in [:u64, :i64],
    do: {:ok, ls, "MuroU64((#{ex} & 255u), 0u)", dst, %{st | used_u64: true}}

  defp emit_cast(:u32, dst, ls, ex, st) when dst in [:u64, :i64],
    do: {:ok, ls, "MuroU64(#{ex}, 0u)", dst, %{st | used_u64: true}}

  defp emit_cast(:u64, :i64, ls, ex, st), do: {:ok, ls, ex, :i64, %{st | used_u64: true}}
  defp emit_cast(:i64, :u64, ls, ex, st), do: {:ok, ls, ex, :u64, %{st | used_u64: true}}
  defp emit_cast(_, _, _, _, _), do: {:error, "unsupported cast in WGSL fragment"}

  defp emit_word_bin(op, :u8, ls, e1, e2, st),
    do: {:ok, ls, "((#{e1} #{bin_sym(op)} #{e2}) & 255u)", :u8, st}

  defp emit_word_bin(op, :u32, ls, e1, e2, st),
    do: {:ok, ls, "(#{e1} #{bin_sym(op)} #{e2})", :u32, st}

  defp emit_word_bin(op, k, ls, e1, e2, st) when k in [:u64, :i64] do
    st = use_u64_op(st, op)
    {:ok, ls, "muro_u64_#{op}(#{e1}, #{e2})", k, st}
  end

  defp emit_word_bin(_, _, _, _, _, _), do: {:error, "unsupported binary word op"}

  defp bin_sym(:add), do: "+"
  defp bin_sym(:sub), do: "-"
  defp bin_sym(:mul), do: "*"
  defp bin_sym(:and), do: "&"
  defp bin_sym(:or), do: "|"
  defp bin_sym(:xor), do: "^"

  defp emit_word_cmp(op, k, ls, e1, e2, st) when k in [:u8, :u32] do
    sym =
      case op do
        :eq -> "=="
        :lt -> "<"
        :le -> "<="
      end

    {:ok, ls, "(#{e1} #{sym} #{e2})", :wbool, st}
  end

  defp emit_word_cmp(:eq, k, ls, e1, e2, st) when k in [:u64, :i64] do
    st = use_u64_op(st, :eq)
    {:ok, ls, "muro_u64_eq(#{e1}, #{e2})", :wbool, st}
  end

  defp emit_word_cmp(op, :u64, ls, e1, e2, st) when op in [:lt, :le] do
    st = use_u64_op(st, op)
    {:ok, ls, "muro_u64_#{op}(#{e1}, #{e2})", :wbool, st}
  end

  defp emit_word_cmp(op, :i64, ls, e1, e2, st) when op in [:lt, :le] do
    fn_op = if op == :lt, do: :ilt, else: :ile
    st = use_u64_op(st, fn_op)
    {:ok, ls, "muro_i64_#{op}(#{e1}, #{e2})", :wbool, st}
  end

  defp emit_word_cmp(_, _, _, _, _, _), do: {:error, "unsupported word comparison"}

  defp emit_word_divrem(:div, :u8, ls, e1, e2, st) do
    st = %{st | used_opt_u32: true, used_u8_div: true}
    {:ok, ls, "muro_u8_div(#{e1}, #{e2})", {:opt, :u8}, st}
  end

  defp emit_word_divrem(:rem, :u8, ls, e1, e2, st) do
    st = %{st | used_opt_u32: true, used_u8_rem: true}
    {:ok, ls, "muro_u8_rem(#{e1}, #{e2})", {:opt, :u8}, st}
  end

  defp emit_word_divrem(:div, :u32, ls, e1, e2, st) do
    st = %{st | used_opt_u32: true, used_u32_div: true}
    {:ok, ls, "muro_u32_div(#{e1}, #{e2})", {:opt, :u32}, st}
  end

  defp emit_word_divrem(:rem, :u32, ls, e1, e2, st) do
    st = %{st | used_opt_u32: true, used_u32_rem: true}
    {:ok, ls, "muro_u32_rem(#{e1}, #{e2})", {:opt, :u32}, st}
  end

  defp emit_word_divrem(:div, :u64, ls, e1, e2, st) do
    st = st |> use_u64_op(:div) |> Map.put(:used_opt_u64, true)
    {:ok, ls, "muro_u64_div(#{e1}, #{e2})", {:opt, :u64}, st}
  end

  defp emit_word_divrem(:rem, :u64, ls, e1, e2, st) do
    st = st |> use_u64_op(:rem) |> Map.put(:used_opt_u64, true)
    {:ok, ls, "muro_u64_rem(#{e1}, #{e2})", {:opt, :u64}, st}
  end

  defp emit_word_divrem(:div, :i64, ls, e1, e2, st) do
    st = st |> use_u64_op(:idiv) |> Map.put(:used_opt_u64, true)
    {:ok, ls, "muro_i64_div(#{e1}, #{e2})", {:opt, :i64}, st}
  end

  defp emit_word_divrem(:rem, :i64, ls, e1, e2, st) do
    st = st |> use_u64_op(:irem) |> Map.put(:used_opt_u64, true)
    {:ok, ls, "muro_i64_rem(#{e1}, #{e2})", {:opt, :i64}, st}
  end

  defp emit_word_const_shift(_op, :u8, ls, e1, 0, st), do: {:ok, ls, "(#{e1} & 255u)", :u8, st}

  defp emit_word_const_shift(:shl, :u8, ls, e1, c, st) when c > 0 and c < 8,
    do: {:ok, ls, "((#{e1} << #{c}u) & 255u)", :u8, st}

  defp emit_word_const_shift(:shr, :u8, ls, e1, c, st) when c > 0 and c < 8,
    do: {:ok, ls, "((#{e1} & 255u) >> #{c}u)", :u8, st}

  defp emit_word_const_shift(_op, :u8, ls, _e1, c, st) when c >= 8,
    do: {:ok, ls, "0u", :u8, st}

  defp emit_word_const_shift(_op, :u32, ls, e1, 0, st), do: {:ok, ls, e1, :u32, st}

  defp emit_word_const_shift(:shl, :u32, ls, e1, c, st) when c > 0 and c < 32,
    do: {:ok, ls, "(#{e1} << #{c}u)", :u32, st}

  defp emit_word_const_shift(:shr, :u32, ls, e1, c, st) when c > 0 and c < 32,
    do: {:ok, ls, "(#{e1} >> #{c}u)", :u32, st}

  defp emit_word_const_shift(_op, :u32, ls, _e1, c, st) when c >= 32,
    do: {:ok, ls, "0u", :u32, st}

  defp emit_word_const_shift(_op, k, ls, e1, 0, st) when k in [:u64, :i64],
    do: {:ok, ls, e1, k, %{st | used_u64: true}}

  defp emit_word_const_shift(:shl, k, ls, e1, 32, st) when k in [:u64, :i64],
    do: {:ok, ls, "MuroU64(0u, (#{e1}).lo)", k, %{st | used_u64: true}}

  defp emit_word_const_shift(:shl, k, ls, _e1, c, st) when k in [:u64, :i64] and c >= 64,
    do: {:ok, ls, "MuroU64(0u, 0u)", k, %{st | used_u64: true}}

  defp emit_word_const_shift(:shr, :u64, ls, e1, 32, st),
    do: {:ok, ls, "MuroU64((#{e1}).hi, 0u)", :u64, %{st | used_u64: true}}

  defp emit_word_const_shift(:shr, :u64, ls, _e1, c, st) when c >= 64,
    do: {:ok, ls, "MuroU64(0u, 0u)", :u64, %{st | used_u64: true}}

  defp emit_word_const_shift(op, k, ls, e1, c, st) do
    amt = min(c, 64)
    emit_word_shift(op, k, ls, e1, "#{amt}u", st)
  end

  defp emit_word_shift(:shl, :u8, ls, e1, ea, st) do
    {:ok, ls, "(muro_shl_8(#{e1}, #{ea}) & 255u)", :u8, %{st | used_shl_8: true}}
  end

  defp emit_word_shift(:shr, :u8, ls, e1, ea, st) do
    {:ok, ls, "(muro_shr_8(#{e1}, #{ea}) & 255u)", :u8, %{st | used_shr_8: true}}
  end

  defp emit_word_shift(:shl, :u32, ls, e1, ea, st) do
    {:ok, ls, "muro_shl_32(#{e1}, #{ea})", :u32, %{st | used_shl_32: true}}
  end

  defp emit_word_shift(:shr, :u32, ls, e1, ea, st) do
    {:ok, ls, "muro_shr_32(#{e1}, #{ea})", :u32, %{st | used_shr_32: true}}
  end

  defp emit_word_shift(:shl, k, ls, e1, ea, st) when k in [:u64, :i64] do
    st = use_u64_op(st, :shl)
    {:ok, ls, "muro_u64_shl(#{e1}, #{ea})", k, st}
  end

  defp emit_word_shift(:shr, :u64, ls, e1, ea, st) do
    st = use_u64_op(st, :shr)
    {:ok, ls, "muro_u64_shr(#{e1}, #{ea})", :u64, st}
  end

  defp emit_word_shift(:shr, :i64, ls, e1, ea, st) do
    st = use_u64_op(st, :ishr)
    {:ok, ls, "muro_i64_shr(#{e1}, #{ea})", :i64, st}
  end

  defp use_u64_op(st, op) do
    ops = MapSet.put(st.used_u64_ops, op)
    %{st | used_u64: true, used_u64_ops: ops}
  end

  # ---------------------------------------------------------------------
  # WGSL Runtime Helpers (exact 2-limb U64/I64 and guarded U8/U32 helpers)
  # ---------------------------------------------------------------------

  defp runtime_helpers(st) do
    ops = expand_u64_deps(st.used_u64_ops)
    parts = []

    parts =
      if st.used_u64 do
        parts ++ ["struct MuroU64 {\n    lo: u32,\n    hi: u32,\n};"]
      else
        parts
      end

    parts =
      if st.used_opt_u32 do
        parts ++ ["struct MuroOptU32 {\n    tag: u32,\n    val: u32,\n};"]
      else
        parts
      end

    parts =
      if st.used_opt_u64 do
        parts ++ ["struct MuroOptU64 {\n    tag: u32,\n    val: MuroU64,\n};"]
      else
        parts
      end

    parts =
      if MapSet.member?(ops, :divrem) do
        parts ++ ["struct MuroU64Pair {\n    q: MuroU64,\n    r: MuroU64,\n};"]
      else
        parts
      end

    parts =
      parts
      |> maybe_add(st.used_shl_8, """
      fn muro_shl_8(x: u32, amount: u32) -> u32 {
          return select(0u, (x << (amount & 7u)) & 255u, amount < 8u);
      }
      """)
      |> maybe_add(st.used_shr_8, """
      fn muro_shr_8(x: u32, amount: u32) -> u32 {
          return select(0u, (x & 255u) >> (amount & 7u), amount < 8u);
      }
      """)
      |> maybe_add(st.used_shl_32, """
      fn muro_shl_32(x: u32, amount: u32) -> u32 {
          return select(0u, x << (amount & 31u), amount < 32u);
      }
      """)
      |> maybe_add(st.used_shr_32, """
      fn muro_shr_32(x: u32, amount: u32) -> u32 {
          return select(0u, x >> (amount & 31u), amount < 32u);
      }
      """)
      |> maybe_add(st.used_u8_div, """
      fn muro_u8_div(a: u32, b: u32) -> MuroOptU32 {
          let bb = b & 255u;
          if (bb == 0u) { return MuroOptU32(0u, 0u); }
          return MuroOptU32(1u, (a & 255u) / bb);
      }
      """)
      |> maybe_add(st.used_u8_rem, """
      fn muro_u8_rem(a: u32, b: u32) -> MuroOptU32 {
          let bb = b & 255u;
          if (bb == 0u) { return MuroOptU32(0u, 0u); }
          return MuroOptU32(1u, (a & 255u) % bb);
      }
      """)
      |> maybe_add(st.used_u32_div, """
      fn muro_u32_div(a: u32, b: u32) -> MuroOptU32 {
          if (b == 0u) { return MuroOptU32(0u, 0u); }
          return MuroOptU32(1u, a / b);
      }
      """)
      |> maybe_add(st.used_u32_rem, """
      fn muro_u32_rem(a: u32, b: u32) -> MuroOptU32 {
          if (b == 0u) { return MuroOptU32(0u, 0u); }
          return MuroOptU32(1u, a % b);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :add), """
      fn muro_u64_add(a: MuroU64, b: MuroU64) -> MuroU64 {
          let lo = a.lo + b.lo;
          let c = select(0u, 1u, lo < a.lo);
          return MuroU64(lo, a.hi + b.hi + c);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :sub), """
      fn muro_u64_sub(a: MuroU64, b: MuroU64) -> MuroU64 {
          let lo = a.lo - b.lo;
          let br = select(0u, 1u, a.lo < b.lo);
          return MuroU64(lo, a.hi - b.hi - br);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :mul), """
      fn muro_u64_mul(a: MuroU64, b: MuroU64) -> MuroU64 {
          let a0 = a.lo & 65535u;
          let a1 = a.lo >> 16u;
          let b0 = b.lo & 65535u;
          let b1 = b.lo >> 16u;
          let p00 = a0 * b0;
          let p01 = a0 * b1;
          let p10 = a1 * b0;
          let p11 = a1 * b1;
          let mid1 = p01 + p10;
          let c1 = select(0u, 1u, mid1 < p01);
          let mid2 = mid1 + (p00 >> 16u);
          let c2 = select(0u, 1u, mid2 < mid1);
          let lo = (p00 & 65535u) | (mid2 << 16u);
          let hi_base = p11 + (mid2 >> 16u) + ((c1 + c2) << 16u);
          let hi = hi_base + a.lo * b.hi + a.hi * b.lo;
          return MuroU64(lo, hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :and), """
      fn muro_u64_and(a: MuroU64, b: MuroU64) -> MuroU64 {
          return MuroU64(a.lo & b.lo, a.hi & b.hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :or), """
      fn muro_u64_or(a: MuroU64, b: MuroU64) -> MuroU64 {
          return MuroU64(a.lo | b.lo, a.hi | b.hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :xor), """
      fn muro_u64_xor(a: MuroU64, b: MuroU64) -> MuroU64 {
          return MuroU64(a.lo ^ b.lo, a.hi ^ b.hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :not), """
      fn muro_u64_not(a: MuroU64) -> MuroU64 {
          return MuroU64(~a.lo, ~a.hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :eq), """
      fn muro_u64_eq(a: MuroU64, b: MuroU64) -> bool {
          return (a.lo == b.lo) && (a.hi == b.hi);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :lt), """
      fn muro_u64_lt(a: MuroU64, b: MuroU64) -> bool {
          return (a.hi < b.hi) || ((a.hi == b.hi) && (a.lo < b.lo));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :le), """
      fn muro_u64_le(a: MuroU64, b: MuroU64) -> bool {
          return (a.hi < b.hi) || ((a.hi == b.hi) && (a.lo <= b.lo));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :ilt), """
      fn muro_i64_lt(a: MuroU64, b: MuroU64) -> bool {
          let ah = a.hi ^ 0x80000000u;
          let bh = b.hi ^ 0x80000000u;
          return (ah < bh) || ((ah == bh) && (a.lo < b.lo));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :ile), """
      fn muro_i64_le(a: MuroU64, b: MuroU64) -> bool {
          let ah = a.hi ^ 0x80000000u;
          let bh = b.hi ^ 0x80000000u;
          return (ah < bh) || ((ah == bh) && (a.lo <= b.lo));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :shl), """
      fn muro_u64_shl(a: MuroU64, n: u32) -> MuroU64 {
          if (n >= 64u) { return MuroU64(0u, 0u); }
          if (n == 0u) { return a; }
          if (n >= 32u) { return MuroU64(0u, a.lo << (n - 32u)); }
          return MuroU64(a.lo << n, (a.hi << n) | (a.lo >> (32u - n)));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :shr), """
      fn muro_u64_shr(a: MuroU64, n: u32) -> MuroU64 {
          if (n >= 64u) { return MuroU64(0u, 0u); }
          if (n == 0u) { return a; }
          if (n >= 32u) { return MuroU64(a.hi >> (n - 32u), 0u); }
          return MuroU64((a.lo >> n) | (a.hi << (32u - n)), a.hi >> n);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :ishr), """
      fn muro_i64_shr(a: MuroU64, n: u32) -> MuroU64 {
          let neg = (a.hi & 0x80000000u) != 0u;
          let fill = select(0u, 0xFFFFFFFFu, neg);
          if (n >= 64u) { return MuroU64(fill, fill); }
          if (n == 0u) { return a; }
          if (n == 32u) { return MuroU64(a.hi, fill); }
          if (n > 32u) {
              let k = n - 32u;
              return MuroU64((a.hi >> k) | (fill << (32u - k)), fill);
          }
          return MuroU64((a.lo >> n) | (a.hi << (32u - n)), (a.hi >> n) | (fill << (32u - n)));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :neg), """
      fn muro_u64_neg(a: MuroU64) -> MuroU64 {
          return muro_u64_add(MuroU64(~a.lo, ~a.hi), MuroU64(1u, 0u));
      }
      """)
      |> maybe_add(MapSet.member?(ops, :clz), """
      fn muro_u64_clz(a: MuroU64) -> u32 {
          if (a.hi != 0u) { return countLeadingZeros(a.hi); }
          return 32u + countLeadingZeros(a.lo);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :divrem), """
      fn muro_u64_divrem(a: MuroU64, b: MuroU64) -> MuroU64Pair {
          if (a.hi == 0u && b.hi == 0u) {
              return MuroU64Pair(MuroU64(a.lo / b.lo, 0u), MuroU64(a.lo % b.lo, 0u));
          }
          if (muro_u64_lt(a, b)) {
              return MuroU64Pair(MuroU64(0u, 0u), a);
          }
          let shift = muro_u64_clz(b) - muro_u64_clz(a);
          var r = a;
          var q = MuroU64(0u, 0u);
          var d = muro_u64_shl(b, shift);
          var steps = shift + 1u;
          loop {
              if (steps == 0u) { break; }
              q = muro_u64_shl(q, 1u);
              if (muro_u64_le(d, r)) {
                  r = muro_u64_sub(r, d);
                  q.lo = q.lo | 1u;
              }
              d = muro_u64_shr(d, 1u);
              steps = steps - 1u;
          }
          return MuroU64Pair(q, r);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :div), """
      fn muro_u64_div(a: MuroU64, b: MuroU64) -> MuroOptU64 {
          if (b.lo == 0u && b.hi == 0u) { return MuroOptU64(0u, MuroU64(0u, 0u)); }
          let pr = muro_u64_divrem(a, b);
          return MuroOptU64(1u, pr.q);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :rem), """
      fn muro_u64_rem(a: MuroU64, b: MuroU64) -> MuroOptU64 {
          if (b.lo == 0u && b.hi == 0u) { return MuroOptU64(0u, MuroU64(0u, 0u)); }
          let pr = muro_u64_divrem(a, b);
          return MuroOptU64(1u, pr.r);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :idiv), """
      fn muro_i64_div(a: MuroU64, b: MuroU64) -> MuroOptU64 {
          if (b.lo == 0u && b.hi == 0u) { return MuroOptU64(0u, MuroU64(0u, 0u)); }
          if (a.lo == 0u && a.hi == 0x80000000u && b.lo == 0xFFFFFFFFu && b.hi == 0xFFFFFFFFu) {
              return MuroOptU64(0u, MuroU64(0u, 0u));
          }
          let sa = (a.hi & 0x80000000u) != 0u;
          let sb = (b.hi & 0x80000000u) != 0u;
          var ua = a;
          if (sa) { ua = muro_u64_neg(a); }
          var ub = b;
          if (sb) { ub = muro_u64_neg(b); }
          let pr = muro_u64_divrem(ua, ub);
          var q = pr.q;
          if (sa != sb) { q = muro_u64_neg(pr.q); }
          return MuroOptU64(1u, q);
      }
      """)
      |> maybe_add(MapSet.member?(ops, :irem), """
      fn muro_i64_rem(a: MuroU64, b: MuroU64) -> MuroOptU64 {
          if (b.lo == 0u && b.hi == 0u) { return MuroOptU64(0u, MuroU64(0u, 0u)); }
          if (a.lo == 0u && a.hi == 0x80000000u && b.lo == 0xFFFFFFFFu && b.hi == 0xFFFFFFFFu) {
              return MuroOptU64(0u, MuroU64(0u, 0u));
          }
          let sa = (a.hi & 0x80000000u) != 0u;
          let sb = (b.hi & 0x80000000u) != 0u;
          var ua = a;
          if (sa) { ua = muro_u64_neg(a); }
          var ub = b;
          if (sb) { ub = muro_u64_neg(b); }
          let pr = muro_u64_divrem(ua, ub);
          var r = pr.r;
          if (sa) { r = muro_u64_neg(pr.r); }
          return MuroOptU64(1u, r);
      }
      """)

    Enum.join(parts, "\n")
  end

  defp expand_u64_deps(ops) do
    ops =
      if MapSet.member?(ops, :idiv) or MapSet.member?(ops, :irem) do
        ops |> MapSet.put(:divrem) |> MapSet.put(:neg)
      else
        ops
      end

    ops =
      if MapSet.member?(ops, :div) or MapSet.member?(ops, :rem) do
        MapSet.put(ops, :divrem)
      else
        ops
      end

    ops =
      if MapSet.member?(ops, :divrem) do
        ops
        |> MapSet.put(:lt)
        |> MapSet.put(:le)
        |> MapSet.put(:sub)
        |> MapSet.put(:shl)
        |> MapSet.put(:shr)
        |> MapSet.put(:clz)
      else
        ops
      end

    if MapSet.member?(ops, :neg), do: MapSet.put(ops, :add), else: ops
  end

  defp maybe_add(list, false, _src), do: list
  defp maybe_add(list, true, src), do: list ++ [String.trim(src)]

  defp groups_fn do
    """
    fn muro_groups(n: u32) -> u32 {
        let q = n / #{@wg}u;
        if (n - q * #{@wg}u == 0u) { return q; }
        return q + 1u;
    }
    """
    |> String.trim()
  end

  # ---------------------------------------------------------------------
  # Utilities
  # ---------------------------------------------------------------------

  defp build_param_fields(scalar_entries, final_scope) do
    taken = MapSet.new(~w(n _pad0 _pad1 _pad2))

    {fields, env_map, _} =
      Enum.reduce(scalar_entries, {[{"n", :n}], %{}, taken}, fn %{id: id, name: name, kind: kind},
                                                                {fs, env, tk} ->
        active? = Map.get(final_scope, name) == id

        if kind in [:u64, :i64] do
          flo = fresh_ident("s_#{safe_ident(name)}_lo", tk)
          tk = MapSet.put(tk, flo)
          fhi = fresh_ident("s_#{safe_ident(name)}_hi", tk)
          tk = MapSet.put(tk, fhi)
          expr = "MuroU64(params.#{flo}, params.#{fhi})"
          env2 = if active?, do: Map.put(env, name, {:val, expr, kind}), else: env

          {fs ++ [{flo, {:scalar_lo, name}}, {fhi, {:scalar_hi, name}}], env2, tk}
        else
          f = fresh_ident("s_#{safe_ident(name)}", tk)
          tk = MapSet.put(tk, f)

          expr =
            case kind do
              :f32 -> "bitcast<f32>(params.#{f})"
              :u8 -> "(params.#{f} & 255u)"
              _ -> "params.#{f}"
            end

          env2 = if active?, do: Map.put(env, name, {:val, expr, kind}), else: env

          {fs ++ [{f, {:scalar, name}}], env2, tk}
        end
      end)

    extra = rem(4 - rem(length(fields), 4), 4)
    padded = fields ++ Enum.map(0..(extra - 1)//1, fn i -> {"_pad#{i}", :pad} end)
    {padded, env_map}
  end

  defp bind_dispatch_nat(env, host) do
    case host.dispatch do
      {:nat, disp_id} ->
        case Map.get(host.nats_by_id, disp_id) do
          %{name: dname} ->
            if Map.get(host.final_scope, dname) == disp_id,
              do: Map.put(env, dname, {:val, "params.n", :nat}),
              else: env

          nil ->
            env
        end

      {:input, disp_vec_id} ->
        case Map.get(host.inputs_by_id, disp_vec_id) do
          %{len_ref: {:param, len_id}} ->
            case Map.get(host.nats_by_id, len_id) do
              %{name: lname} ->
                if Map.get(host.final_scope, lname) == len_id,
                  do: Map.put(env, lname, {:val, "params.n", :nat}),
                  else: env

              nil ->
                env
            end

          _ ->
            env
        end
    end
  end

  defp build_buf_renames(names) do
    taken = MapSet.new(@wgsl_kw)

    {pairs, _} =
      Enum.map_reduce(names, taken, fn name, tk ->
        base = "buf_" <> safe_ident(name)
        fresh = fresh_ident(base, tk)
        {{name, fresh}, MapSet.put(tk, fresh)}
      end)

    Map.new(pairs)
  end

  defp fresh_ident(base, taken) do
    if MapSet.member?(taken, base) do
      Stream.iterate(1, &(&1 + 1))
      |> Enum.find_value(fn i ->
        c = "#{base}_#{i}"
        if MapSet.member?(taken, c), do: nil, else: c
      end)
    else
      base
    end
  end

  defp fresh_tmp(prefix, st) do
    n = st.tmp
    {"_t#{n}_#{prefix}", %{st | tmp: n + 1}}
  end

  defp safe_ident(name) when is_binary(name) do
    cleaned = String.replace(name, ~r/[^A-Za-z0-9_]/, "_")

    cleaned =
      if cleaned == "" or cleaned == "_" or String.starts_with?(cleaned, "__"),
        do: "v",
        else: cleaned

    cleaned = if cleaned =~ ~r/^[0-9]/, do: "v_" <> cleaned, else: cleaned
    if cleaned in @wgsl_kw, do: "v_" <> cleaned, else: cleaned
  end

  defp safe_ident(_), do: "v"

  defp nat_ty?(:nat), do: true
  defp nat_ty?({:nat, _}), do: true
  defp nat_ty?(_), do: false

  defp nat_bound({:nat, b}) when is_integer(b) and b >= 0, do: b
  defp nat_bound(:nat), do: @u32_max

  defp strip_nat_bound({:nat, _}), do: :nat
  defp strip_nat_bound({:pair, a, b}), do: {:pair, strip_nat_bound(a), strip_nat_bound(b)}
  defp strip_nat_bound(ty), do: ty

  defp check_type_compat(t, t), do: :ok
  defp check_type_compat(t, nil), do: if(t != nil, do: :ok, else: {:error, "type mismatch"})
  defp check_type_compat(nil, _), do: :ok

  defp check_type_compat(t1, t2) do
    if strip_nat_bound(t1) == strip_nat_bound(t2),
      do: :ok,
      else: {:error, "type mismatch: #{inspect(t1)} vs #{inspect(t2)}"}
  end

  defp indent(lines), do: Enum.map(lines, &"    #{&1}")

  defp lams(term, acc \\ [])
  defp lams({:lam, q, ty, name, body}, acc), do: lams(body, [{q, ty, name} | acc])
  defp lams(body, acc), do: {Enum.reverse(acc), body}

  defp pis(term, acc \\ [])
  defp pis({:pi, q, ty, name, body}, acc), do: pis(body, [{q, ty, name} | acc])
  defp pis(ret, acc), do: {Enum.reverse(acc), ret}

  defp pi_qtys({:pi, q, _, _, body}), do: [q | pi_qtys(body)]
  defp pi_qtys(_), do: []

  defp one_lam({:lam, _, _, name, body}), do: {:ok, name, body}
  defp one_lam(_), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp var_name({:var, name}), do: {:ok, name}
  defp var_name(_), do: {:error, "non-scalar body is outside the U32 fragment"}

  defp spine(term, acc \\ [])
  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine({:var, name}, acc), do: {name, acc}
  defp spine({:def, name}, acc), do: {name, acc}
  defp spine(_, _), do: nil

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

  defp nat_closed(:ze), do: {:ok, 0}
  defp nat_closed({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_closed({:su, t}) do
    case nat_closed(t) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_closed(_), do: :error

  defp erased_qty?(q), do: Muro.Grade.kernel_qty(q) == :erased

  defp mentions_var?(name, {:var, name}), do: true
  defp mentions_var?(name, {:def, name}), do: true
  defp mentions_var?(name, {:ann, e, _ty}), do: mentions_var?(name, e)
  defp mentions_var?(name, {:lam, _, _, name, _}), do: false
  defp mentions_var?(name, {:lam, _, _, _, body}), do: mentions_var?(name, body)

  defp mentions_var?(name, {:letp, s, a, b, body}) do
    mentions_var?(name, s) or (name != a and name != b and mentions_var?(name, body))
  end

  defp mentions_var?(name, {:mnat, s, _mv, _mot, z, pn, sb}) do
    mentions_var?(name, s) or mentions_var?(name, z) or
      (name != pn and mentions_var?(name, sb))
  end

  defp mentions_var?(name, {:munit, s, _mv, _mot, body}) do
    mentions_var?(name, s) or mentions_var?(name, body)
  end

  defp mentions_var?(name, {:mdata, s, _mv, _mot, branches}) do
    mentions_var?(name, s) or
      Enum.any?(branches, fn {_c, bs, b} ->
        name not in bs and mentions_var?(name, b)
      end)
  end

  defp mentions_var?(name, {:mopt, s, _mv, _mot, branches}) do
    mentions_var?(name, s) or
      Enum.any?(branches, fn {_c, bs, b} ->
        name not in bs and mentions_var?(name, b)
      end)
  end

  defp mentions_var?(name, {:mwbool, s, _mv, _mot, branches}) do
    mentions_var?(name, s) or
      Enum.any?(branches, fn {_c, _bs, b} -> mentions_var?(name, b) end)
  end

  defp mentions_var?(name, t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_var?(name, &1))

  defp mentions_var?(name, t) when is_list(t), do: Enum.any?(t, &mentions_var?(name, &1))
  defp mentions_var?(_, _), do: false
end
