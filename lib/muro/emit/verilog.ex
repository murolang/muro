defmodule Muro.Emit.Verilog do
  @moduledoc """
  Synthesizable combinational Verilog-2001 emitter for checked Muro books
  (Slice 1).

  Emits one combinational Verilog module per exported `run` definition in the
  closed Slice 1 fragment:

    * Parameters and results over `WBool`, `U8`, `U32`, `U64`, `I64`,
      all-nullary `data` (encoded as an unsigned tag in declaration order),
      `Opt` of any fragment type (MSB valid bit plus packed payload, `wnone`
      all zeros), pairs (`A × B`, flattened MSB-first), non-recursive
      single-constructor records and `unboxed data` (live fields flattened
      MSB-first, erased fields omitted), and statically sized inductive
      vectors (`Vec A N` for closed `Nat` `N`, elements packed MSB-first).
    * Wrapping `addi`, `subi`, `muli`; bitwise `andi`, `ori`, `xori`, `noti`;
      comparisons `eqi`, `lti`, `lei` (signed two's complement on `I64`,
      unsigned on `U8`, `U32`, `U64`); casts `asU8`, `asU32`, `asU64`,
      `asI64`; checked `addc`, `subc`, `mulc` returning `Opt`; and total
      guarded `shli` and `shri` (both closed `Nat` and `toNat` of a word,
      using Muro's out-of-range guards and signed arithmetic right shift on
      `I64`).
    * `divi` and `remi` only when both operands are closed word literals of
      the same kind. Those fold through `Muro.Word` to an `Opt` constant
      (`wnone` for a zero divisor and for `I64` minimum divided by -1).
      No divider is emitted.
    * `match` on `WBool`, `Opt`, all-nullary data, single-constructor
      records, and statically sized vectors lowered as combinational
      multiplexers and wire slices using `wire` and `assign` only.
    * Calls to earlier exported runs lowered as module instantiations, and
      calls to internal or imported helpers inlined, with structurally
      recursive folds over statically sized vectors fully unrolled.

  Everything outside this fragment is refused by name
  (`verilog:scope: run NAME: REASON`), never approximated: `F32`, `Tensor`,
  `String`, `Bytes`, `Slice`, `Nat`, `Unit`, `Atom`, `Empty`, streams,
  recursive or multi-constructor payload data (heap allocation), closures,
  and unbounded or data-dependent recursion. Every other `divi` or `remi`
  is refused the same way, including a variable dividend with a literal
  divisor, and two variables.

  The Verilog backend is trusted generated code, covered by emit tests.
  There is no verified compilation.
  """

  import Bitwise

  alias Muro.{Emit, Grade, Word}
  alias Muro.Emit.{Name, VerilogScope}

  @trust "// The Verilog backend is trusted generated code, covered by emit tests. There is no verified compilation."
  @max_vec_len 1024
  @max_unroll_depth 2048

  # Verilog-2001 (IEEE 1364-2001) and SystemVerilog (IEEE 1800) reserved keywords
  # plus emitter-owned port names so emitted files parse cleanly in both modes.
  @reserved MapSet.new(~w(
    accept_on alias always always_comb always_ff always_latch and assert assign
    assume automatic before begin bind bins binsof bit break buf bufif0 bufif1
    byte case casex casez cell chandle checker class clocking cmos config const
    constraint context continue cover covergroup coverpoint cross deassign
    default defparam design disable dist do edge else end endcase endchecker
    endclass endclocking endconfig endfunction endgenerate endgroup
    endinterface endmodule endpackage endprimitive endprogram endproperty
    endspecify endsequence endtable endtask enum event eventually expect export
    extends extern final first_match for force foreach forever fork forkjoin
    function generate genvar global highz0 highz1 if iff ifnone ignore_bins
    illegal_bins implements implies import in incdir include initial inout
    input inside instance int integer interconnect interface intersect join
    join_any join_none large let liblist library local localparam logic longint
    macromodule matches medium modport module nand negedge nettype new nexttime
    nmos nor noshowcancelled not notif0 notif1 null or output package packed
    parameter pmos posedge primitive priority program property protected pull0
    pull1 pulldown pullup pulsestyle_ondetect pulsestyle_onevent pure rand
    randc randcase randsequence rcmos real realtime ref reg reject_on release
    repeat restrict return rnmos rpmos rtran rtranif0 rtranif1 s_always
    s_eventually s_nexttime s_until s_until_with scalared sequence shortint
    shortreal showcancelled signed small soft solve specify specparam static
    string strong strong0 strong1 struct super supply0 supply1 sync_accept_on
    sync_reject_on table tagged task this throughout time timeprecision
    timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior trireg type
    typedef union unique unique0 unsigned until until_with untyped use uwire
    var vectored virtual void wait wait_order wand weak weak0 weak1 while
    wildcard wire with within wor xnor xor
    muro_out
  ))

  @doc false
  def trust_line, do: @trust

  @doc """
  Render `book` as one combinational Verilog-2001 file.

  Options:
    * `explain: true` - list every refused exported run in book order instead
      of only the first.
    * `entry: path` - select exported runs declared in `path` as the top-level
      modules (imported definitions stay available as inlined helpers).
  """
  def render(book, stem, opts \\ [])
      when is_list(book) and is_binary(stem) and is_list(opts) do
    explain? = Keyword.get(opts, :explain, false) == true
    entry = Keyword.get(opts, :entry)

    case Emit.refuse_may_fail(book) do
      {:error, _} = err ->
        err

      :ok ->
        compile(book, stem, entry, explain?)
    end
  end

  # ---------------------------------------------------------------------
  # Book preparation and top-level orchestration
  # ---------------------------------------------------------------------

  defp compile(book, stem, entry, explain?) do
    defs = collect_defs(book)
    datas = collect_datas(book)
    vec_specs = collect_vec_specs(datas)
    ctors = collect_ctors(datas)
    targets = select_targets(book, entry)

    if targets == [] do
      {:error, "verilog:scope: #{stem}.muro has no exported run to emit"}
    else
      {mod_names, _used} = claim_module_names(targets)

      ctx = %{
        book: book,
        defs: defs,
        datas: datas,
        vec_specs: vec_specs,
        ctors: ctors,
        mod_names: mod_names,
        target_set: MapSet.new(targets, & &1.name),
        sigs: %{},
        sig_faults: %{}
      }

      {sigs, sig_faults} = check_all_sigs(targets, ctx)
      ctx = %{ctx | sigs: sigs, sig_faults: sig_faults}

      {results, body_faults} = lower_all_targets(targets, ctx)

      all_faults = merge_faults(targets, sig_faults, body_faults)

      cond do
        all_faults != [] ->
          format_faults(all_faults, explain?)

        true ->
          case topo_order(targets, results) do
            {:ok, ordered} ->
              {:ok, format_file(stem, ordered, results)}

            {:error, cycle_faults} ->
              format_faults(cycle_faults, explain?)
          end
      end
    end
  end

  defp collect_defs(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :kind, :def) == :def and is_binary(Map.get(d, :name)) and
           Map.has_key?(d, :type) and Map.has_key?(d, :body) do
        Map.put(acc, d.name, d)
      else
        acc
      end
    end)
  end

  defp collect_datas(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :kind) == :data and is_binary(Map.get(d, :name)) do
        Map.put(acc, d.name, d)
      else
        acc
      end
    end)
  end

  defp collect_ctors(datas) do
    Enum.reduce(datas, %{}, fn {dname, d}, acc ->
      Enum.reduce(Map.get(d, :ctors, []), acc, fn ctor, acc2 ->
        Map.put(acc2, ctor.name, {dname, d, ctor})
      end)
    end)
  end

  defp select_targets(book, entry) do
    Enum.filter(book, fn d ->
      Map.get(d, :kind, :def) == :def and
        Map.get(d, :mode) == :run and
        Map.get(d, :export, true) != false and
        not Map.get(d, :prelude, false) and
        in_entry?(d, entry)
    end)
  end

  defp in_entry?(d, entry) when is_binary(entry) do
    case Map.get(d, :file) do
      nil -> true
      "std:" <> _ -> false
      file -> file == entry or Path.expand(file) == Path.expand(entry)
    end
  end

  defp in_entry?(d, nil) do
    case Map.get(d, :file) do
      "std:" <> _ -> false
      _ -> true
    end
  end

  defp claim_module_names(targets) do
    Enum.reduce(targets, {%{}, @reserved}, fn d, {map, used} ->
      base = spell_ident(d.name)
      {chosen, used} = Name.claim(base, used)
      {Map.put(map, d.name, chosen), used}
    end)
  end

  defp format_faults(faults, false) do
    {name, reason} = hd(faults)
    {:error, VerilogScope.line(name, reason)}
  end

  defp format_faults(faults, true) do
    lines = Enum.map_join(faults, "\n", fn {name, reason} -> VerilogScope.line(name, reason) end)
    {:error, lines}
  end

  defp merge_faults(targets, sig_faults, body_faults) do
    Enum.flat_map(targets, fn d ->
      cond do
        Map.has_key?(sig_faults, d.name) -> [{d.name, Map.fetch!(sig_faults, d.name)}]
        Map.has_key?(body_faults, d.name) -> [{d.name, Map.fetch!(body_faults, d.name)}]
        true -> []
      end
    end)
  end

  # ---------------------------------------------------------------------
  # Static vector recognition
  # ---------------------------------------------------------------------

  # Recognizes inductive length-indexed vectors such as `Vec (A : Type) : Nat -> Type`
  # with 2 constructors:
  #   - nil: index 0, 0 live fields
  #   - cons: index `suc n`, with optional index binder `n : Nat`, one element field,
  #     and one recursive tail field `V ... n`.
  defp collect_vec_specs(datas) do
    Enum.reduce(datas, %{}, fn {name, d}, acc ->
      case match_vec_decl(d) do
        {:ok, spec} -> Map.put(acc, name, spec)
        :no -> acc
      end
    end)
  end

  defp match_vec_decl(%{name: name, ctors: [c1, c2]} = d) do
    params = Map.get(d, :params, [])
    indices = Map.get(d, :indices, [])

    with true <- length(indices) == 1,
         true <- nat_index?(hd(indices)),
         {:ok, param_names} <- uniform_param_names(params),
         {:ok, nil_c, cons_c} <- split_vec_ctors(name, param_names, c1, c2),
         {:ok, roles, elem_ast} <- parse_cons_ctor(name, param_names, cons_c) do
      {:ok,
       %{
         name: name,
         params: params,
         nil_ctor: nil_c.name,
         cons_ctor: cons_c.name,
         cons_roles: roles,
         elem_ast: elem_ast
       }}
    else
      _ -> :no
    end
  end

  defp match_vec_decl(_), do: :no

  defp uniform_param_names(params) do
    names =
      Enum.map(params, fn
        {_q, x, _a} when is_binary(x) and x != "" and x != "_" -> x
        _ -> nil
      end)

    if Enum.all?(names, &is_binary/1) and length(Enum.uniq(names)) == length(names) do
      {:ok, names}
    else
      :no
    end
  end

  defp uniform_param_args?(pargs, param_names) do
    length(pargs) == length(param_names) and
      Enum.zip(pargs, param_names)
      |> Enum.all?(fn {arg, pname} -> strip_ann(arg) == {:var, pname} end)
  end

  defp nat_index?({_q, _x, ty}), do: strip_ann(ty) == :nat
  defp nat_index?(ty), do: strip_ann(ty) == :nat

  defp split_vec_ctors(dname, param_names, c1, c2) do
    case {vec_ctor_kind(dname, param_names, c1), vec_ctor_kind(dname, param_names, c2)} do
      {nil, :cons} -> {:ok, c1, c2}
      {:cons, nil} -> {:ok, c2, c1}
      _ -> :no
    end
  end

  defp vec_ctor_kind(dname, param_names, ctor) do
    {pis, ret} = split_telescope(ctor.type)
    {head, args} = app_spine(ret)
    nparams = length(param_names)

    binder_names =
      pis
      |> Enum.map(fn {_q, _ty, x} -> x end)
      |> Enum.filter(&(is_binary(&1) and &1 != "" and &1 != "_"))

    shadows_param? = Enum.any?(binder_names, &(&1 in param_names))

    if head_name(head) == dname and length(args) == nparams + 1 and not shadows_param? do
      {pargs, [idx_raw]} = Enum.split(args, nparams)
      idx = strip_ann(idx_raw)

      if uniform_param_args?(pargs, param_names) do
        cond do
          idx in [:ze, {:nat, 0}] and Enum.all?(pis, fn {q, _, _} -> erased_qty?(q) end) ->
            nil

          match?({:su, {:var, v}} when is_binary(v), idx) ->
            :cons

          true ->
            :other
        end
      else
        :other
      end
    else
      :other
    end
  end

  defp parse_cons_ctor(dname, param_names, ctor) do
    {pis, ret} = split_telescope(ctor.type)
    {_head, ret_args} = app_spine(ret)
    {:su, {:var, idx_var}} = ret_args |> List.last() |> strip_ann()

    local_binders =
      pis
      |> Enum.map(fn {_q, _ty, x} -> x end)
      |> Enum.filter(&(is_binary(&1) and &1 != "" and &1 != "_"))

    idx_count = Enum.count(local_binders, &(&1 == idx_var))

    # Classify each telescope binder of `cons` as :len, :elem, :tail, or :erased.
    classified =
      pis
      |> Enum.with_index()
      |> Enum.map(fn {{q, ty, x}, pos} ->
        ty1 = strip_ann(ty)

        cond do
          x == idx_var and ty1 == :nat ->
            {:len, x}

          erased_qty?(q) ->
            {:erased, x}

          vec_tail_type?(dname, param_names, idx_var, ty1) ->
            {:tail, x}

          true ->
            {:elem, pos, x, ty1}
        end
      end)

    lens = Enum.filter(classified, &match?({:len, _}, &1))
    elems = Enum.filter(classified, &match?({:elem, _, _, _}, &1))
    tails = Enum.filter(classified, &match?({:tail, _}, &1))

    if idx_count == 1 and length(lens) == 1 and length(elems) == 1 and length(tails) == 1 do
      [{:elem, elem_pos, _ex, elem_ty}] = elems

      earlier_binders =
        pis
        |> Enum.take(elem_pos)
        |> Enum.map(fn {_q, _ty, x} -> x end)
        |> Enum.filter(&(is_binary(&1) and &1 != "" and &1 != "_"))

      # Element type must not depend on constructor-local binders such as the index.
      if Enum.any?(earlier_binders, &ast_mentions_name?(elem_ty, &1)) do
        :no
      else
        roles =
          Enum.map(classified, fn
            {:len, _} -> :len
            {:erased, _} -> :erased
            {:tail, _} -> :tail
            {:elem, _, _, _} -> :elem
          end)

        {:ok, roles, elem_ty}
      end
    else
      :no
    end
  end

  defp vec_tail_type?(dname, param_names, idx_var, ty) do
    {head, args} = app_spine(ty)
    nparams = length(param_names)

    if head_name(head) == dname and length(args) == nparams + 1 do
      {pargs, [idx_raw]} = Enum.split(args, nparams)
      uniform_param_args?(pargs, param_names) and strip_ann(idx_raw) == {:var, idx_var}
    else
      false
    end
  end

  # ---------------------------------------------------------------------
  # Signature checking (ports and return types)
  # ---------------------------------------------------------------------

  defp check_all_sigs(targets, ctx) do
    Enum.reduce(targets, {%{}, %{}}, fn d, {sigs, faults} ->
      case check_sig(d, ctx) do
        {:ok, sig} -> {Map.put(sigs, d.name, sig), faults}
        {:error, reason} -> {sigs, Map.put(faults, d.name, reason)}
      end
    end)
  end

  defp check_sig(d, ctx) do
    {pis, ret_ast} = split_telescope(d.type)
    mod_used = ctx.mod_names |> Map.values() |> MapSet.new()
    port_used = MapSet.union(@reserved, mod_used)

    with {:ok, params, _used} <- resolve_sig_params(pis, 0, port_used, ctx),
         {:ok, ret_ty} <- resolve_port_type(ret_ast, "result", ctx) do
      {:ok,
       %{
         name: d.name,
         mod_name: Map.fetch!(ctx.mod_names, d.name),
         params: params,
         ret: ret_ty,
         all_pis: pis
       }}
    end
  end

  defp resolve_sig_params([], _idx, used, _ctx), do: {:ok, [], used}

  defp resolve_sig_params([{q, dom, x} | rest], idx, used, ctx) do
    if erased_qty?(q) do
      # Erased parameters on an exported run carry no hardware port. If the
      # remaining type still mentions `x` (e.g. a non-static `Vec A n` or an
      # abstract `A : Type`), resolving the later parameter or result type
      # refuses it cleanly by name.
      resolve_sig_params(rest, idx, used, ctx)
    else
      label = if x in [nil, "", "_"], do: "parameter ##{idx}", else: "parameter #{x}"

      with {:ok, ty} <- resolve_port_type(dom, label, ctx) do
        base =
          if x in [nil, "", "_"] do
            "p_#{idx}"
          else
            spell_ident(x)
          end

        {port_name, used1} = Name.claim(base, used)

        with {:ok, more, used2} <- resolve_sig_params(rest, idx + 1, used1, ctx) do
          {:ok, [{x, port_name, ty} | more], used2}
        end
      end
    end
  end

  defp resolve_port_type(ast, who, ctx) do
    case resolve_type(ast, %{}, MapSet.new(), MapSet.new(), ctx) do
      {:ok, ty} -> {:ok, ty}
      {:error, reason} -> {:error, "#{who} #{reason}"}
    end
  end

  # ---------------------------------------------------------------------
  # Type resolution and bit widths
  # ---------------------------------------------------------------------

  defp resolve_type(ast, tenv, seen_defs, seen_data, ctx) do
    case strip_ann(ast) do
      {:word, :bool, []} ->
        {:ok, :wbool}

      {:word, {:ty, :u8}, []} ->
        {:ok, :u8}

      {:word, {:ty, :u32}, []} ->
        {:ok, :u32}

      {:word, {:ty, :u64}, []} ->
        {:ok, :u64}

      :i64 ->
        {:ok, :i64}

      {:word, {:optk, k}, []} when k in [:u8, :u32, :u64, :i64] ->
        {:ok, {:opt, k}}

      {:word, :opt, [inner]} ->
        with {:ok, inner_ty} <- resolve_type(inner, tenv, seen_defs, seen_data, ctx) do
          {:ok, {:opt, inner_ty}}
        end

      {:prod, a, b} ->
        with {:ok, ta} <- resolve_type(a, tenv, seen_defs, seen_data, ctx),
             {:ok, tb} <- resolve_type(b, tenv, seen_defs, seen_data, ctx) do
          {:ok, {:pair, ta, tb}}
        end

      :f32ty ->
        {:error, "uses F32, which is outside the Verilog fragment"}

      {:tensor, _, _} ->
        {:error, "uses Tensor, which is outside the Verilog fragment"}

      :string ->
        {:error, "uses String, which is outside the Verilog fragment"}

      :bytes ->
        {:error, "uses Bytes, which is outside the Verilog fragment"}

      :slice ->
        {:error, "uses Slice, which is outside the Verilog fragment"}

      :nat ->
        {:error, "has layout Nat, which is outside the Verilog fragment"}

      :unit ->
        {:error, "has layout Unit, which is outside the Verilog fragment"}

      :empty ->
        {:error, "has layout Empty, which is outside the Verilog fragment"}

      :atom ->
        {:error, "has layout Atom, which is outside the Verilog fragment"}

      {:stream, _} ->
        {:error, "uses Stream, which is outside the Verilog fragment"}

      {:nu, _, _} ->
        {:error, "uses Stream (nu), which is outside the Verilog fragment"}

      {:nu, _} ->
        {:error, "uses Stream (nu), which is outside the Verilog fragment"}

      {:pi, _, _, _, _} ->
        {:error, "has function type (closures are outside the Verilog fragment)"}

      {:idt, _, _, _} ->
        {:error, "has identity type, which is outside the Verilog fragment"}

      :typ ->
        {:error, "has Type layout, which is outside the Verilog fragment"}

      {:var, name} ->
        resolve_named_type(name, [], tenv, seen_defs, seen_data, ctx)

      {:def, name} ->
        resolve_named_type(name, [], tenv, seen_defs, seen_data, ctx)

      {:app, _, _} = app ->
        {head, args} = app_spine(app)

        case head_name(head) do
          nil ->
            {:error, "has unsupported type application"}

          name ->
            resolve_named_type(name, args, tenv, seen_defs, seen_data, ctx)
        end

      other ->
        {:error, "has unsupported type #{inspect(other)}"}
    end
  end

  defp resolve_named_type(name, args, tenv, seen_defs, seen_data, ctx) do
    cond do
      args == [] and Map.has_key?(tenv, name) ->
        case Map.fetch!(tenv, name) do
          {:type_val, ast} -> resolve_type(ast, %{}, seen_defs, seen_data, ctx)
          {:resolved_type, ty} -> {:ok, ty}
          other -> {:error, "has non-type binding #{name} (#{inspect(other)})"}
        end

      Map.has_key?(ctx.vec_specs, name) ->
        resolve_vec_type(Map.fetch!(ctx.vec_specs, name), args, tenv, seen_defs, seen_data, ctx)

      Map.has_key?(ctx.datas, name) ->
        resolve_data_type(Map.fetch!(ctx.datas, name), args, tenv, seen_defs, seen_data, ctx)

      Map.has_key?(ctx.defs, name) and not MapSet.member?(seen_defs, name) ->
        unfold_type_def(Map.fetch!(ctx.defs, name), args, tenv, seen_defs, seen_data, ctx)

      true ->
        {:error, "has non-concrete type #{name}"}
    end
  end

  defp unfold_type_def(defn, args, tenv, seen_defs, seen_data, ctx) do
    case apply_type_lams(defn.body, args, tenv, %{}) do
      {:ok, body, new_tenv} ->
        resolve_type(body, new_tenv, MapSet.put(seen_defs, defn.name), seen_data, ctx)

      :error ->
        {:error, "has non-concrete type #{defn.name}"}
    end
  end

  defp apply_type_lams(body, [], _caller_env, acc), do: {:ok, body, acc}

  defp apply_type_lams({:lam, _q, _dom, x, body}, [arg | rest], caller_env, acc) do
    val = {:type_val, subst_type_ast(arg, caller_env)}
    apply_type_lams(body, rest, caller_env, Map.put(acc, x, val))
  end

  defp apply_type_lams(_body, _args, _caller_env, _acc), do: :error

  defp resolve_vec_type(spec, args, tenv, seen_defs, seen_data, ctx) do
    nparams = length(spec.params)

    cond do
      MapSet.member?(seen_data, spec.name) ->
        {:error, "type #{spec.name} is recursive (requires heap allocation)"}

      length(args) != nparams + 1 ->
        {:error, "type #{spec.name} expects #{nparams + 1} type/index arguments"}

      true ->
        {pargs, [len_ast]} = Enum.split(args, nparams)
        ptenv = bind_data_params(spec.params, pargs, tenv)

        case eval_closed_nat(len_ast, tenv, ctx) do
          {:ok, len} when len > @max_vec_len ->
            {:error, "type #{spec.name} has static length #{len} above limit #{@max_vec_len}"}

          {:ok, len} ->
            seen_data2 = MapSet.put(seen_data, spec.name)

            with {:ok, elem_ty} <-
                   resolve_type(spec.elem_ast, ptenv, seen_defs, seen_data2, ctx) do
              {:ok, {:vec, spec.name, elem_ty, len}}
            end

          :error ->
            {:error, "has non-static vector length on #{spec.name}"}
        end
    end
  end

  defp resolve_data_type(%{name: name, ctors: ctors} = d, args, tenv, seen_defs, seen_data, ctx) do
    cond do
      Map.get(d, :indices, []) != [] ->
        {:error, "type #{name} is indexed (only statically sized vectors are supported)"}

      ctors == [] ->
        {:error, "type #{name} has 0 constructors"}

      enum_data?(d) ->
        names = Enum.map(ctors, & &1.name)
        {:ok, {:enum, name, names, tag_bits(length(names))}}

      length(ctors) == 1 ->
        if MapSet.member?(seen_data, name) do
          {:error, "type #{name} is recursive (requires heap allocation)"}
        else
          [ctor] = ctors
          ptenv = bind_data_params(Map.get(d, :params, []), args, tenv)
          {pis, _ret} = split_telescope(ctor.type)
          seen_data2 = MapSet.put(seen_data, name)

          case resolve_record_fields(pis, name, ptenv, seen_defs, seen_data2, ctx, [], []) do
            {:ok, live_fields, mask} ->
              total_w =
                Enum.reduce(live_fields, 0, fn {_fn, fty}, acc -> acc + bit_width(fty) end)

              {:ok, {:record, name, ctor.name, live_fields, mask, total_w}}

            {:error, _} = err ->
              err
          end
        end

      true ->
        if data_mentions_self?(d) do
          {:error, "type #{name} is recursive (requires heap allocation)"}
        else
          {:error,
           "type #{name} has #{length(ctors)} constructors with fields (requires heap allocation)"}
        end
    end
  end

  defp resolve_record_fields([], _dname, _ptenv, _sdefs, _sdata, _ctx, live_acc, mask_acc) do
    {:ok, Enum.reverse(live_acc), Enum.reverse(mask_acc)}
  end

  defp resolve_record_fields(
         [{q, fty_ast, fname} | rest],
         dname,
         ptenv,
         sdefs,
         sdata,
         ctx,
         live_acc,
         mask_acc
       ) do
    if erased_qty?(q) do
      resolve_record_fields(rest, dname, ptenv, sdefs, sdata, ctx, live_acc, [:erased | mask_acc])
    else
      case resolve_type(fty_ast, ptenv, sdefs, sdata, ctx) do
        {:ok, fty} ->
          resolve_record_fields(
            rest,
            dname,
            ptenv,
            sdefs,
            sdata,
            ctx,
            [{fname, fty} | live_acc],
            [{:live, fname, fty} | mask_acc]
          )

        {:error, reason} ->
          if String.contains?(reason, "is recursive") do
            {:error, "type #{dname} is recursive (requires heap allocation)"}
          else
            flabel = if fname in [nil, "", "_"], do: "field", else: "field #{fname}"
            {:error, "#{flabel} of #{dname} #{reason}"}
          end
      end
    end
  end

  defp data_mentions_self?(%{name: name, ctors: ctors}) do
    Enum.any?(ctors, fn ctor ->
      {pis, _ret} = split_telescope(ctor.type)

      Enum.any?(pis, fn {q, ty, _x} ->
        not erased_qty?(q) and ast_mentions_name?(ty, name)
      end)
    end)
  end

  defp ast_mentions_name?({:var, name}, name), do: true
  defp ast_mentions_name?({:def, name}, name), do: true

  defp ast_mentions_name?(t, name) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&ast_mentions_name?(&1, name))

  defp ast_mentions_name?(t, name) when is_list(t),
    do: Enum.any?(t, &ast_mentions_name?(&1, name))

  defp ast_mentions_name?(_, _), do: false

  defp bind_data_params(params, args, caller_env) do
    params
    |> Enum.zip(args)
    |> Enum.reduce(%{}, fn
      {{_q, x, _a}, arg}, acc when is_binary(x) ->
        Map.put(acc, x, {:type_val, subst_type_ast(arg, caller_env)})

      _, acc ->
        acc
    end)
  end

  defp subst_type_ast({:var, x} = t, env) do
    case Map.get(env, x) do
      {:type_val, ast} -> ast
      {:nat_val, n} -> {:nat, n}
      _ -> t
    end
  end

  defp subst_type_ast({:ann, t, _}, env), do: subst_type_ast(t, env)

  defp subst_type_ast({:pi, q, a, x, b}, env) do
    {:pi, q, subst_type_ast(a, env), x, subst_type_ast(b, Map.delete(env, x))}
  end

  defp subst_type_ast({:lam, q, a, x, b}, env) do
    {:lam, q, subst_type_ast(a, env), x, subst_type_ast(b, Map.delete(env, x))}
  end

  defp subst_type_ast(t, env) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst_type_ast(&1, env)) |> List.to_tuple()
  end

  defp subst_type_ast(t, env) when is_list(t), do: Enum.map(t, &subst_type_ast(&1, env))
  defp subst_type_ast(t, _env), do: t

  @doc false
  def bit_width(:wbool), do: 1
  def bit_width(:u8), do: 8
  def bit_width(:u32), do: 32
  def bit_width(:u64), do: 64
  def bit_width(:i64), do: 64
  def bit_width({:enum, _name, _ctors, w}), do: w
  def bit_width({:opt, inner}), do: 1 + bit_width(inner)
  def bit_width({:pair, a, b}), do: bit_width(a) + bit_width(b)
  def bit_width({:record, _name, _ctor, _fields, _mask, w}), do: w
  def bit_width({:vec, _name, _elem, 0}), do: 1
  def bit_width({:vec, _name, elem, len}) when len > 0, do: len * bit_width(elem)

  defp tag_bits(k) when k <= 2, do: 1
  defp tag_bits(k), do: bit_len(k - 1, 0)

  defp bit_len(0, acc), do: max(acc, 1)
  defp bit_len(n, acc), do: bit_len(n >>> 1, acc + 1)

  # ---------------------------------------------------------------------
  # Closed Nat evaluation for static vector lengths and shift counts
  # ---------------------------------------------------------------------

  @closed_nat_fuel 4096

  defp eval_closed_nat(ast, env, ctx), do: eval_closed_nat(ast, env, ctx, @closed_nat_fuel)

  defp eval_closed_nat(_ast, _env, _ctx, fuel) when fuel <= 0, do: :error

  defp eval_closed_nat(ast, env, ctx, fuel) do
    case strip_ann(ast) do
      :ze ->
        {:ok, 0}

      {:nat, n} when is_integer(n) and n >= 0 ->
        {:ok, n}

      {:su, u} ->
        with {:ok, n} <- eval_closed_nat(u, env, ctx, fuel - 1), do: {:ok, n + 1}

      {:var, x} ->
        case Map.get(env, x) do
          {:nat_val, n} -> {:ok, n}
          {:type_val, t} -> eval_closed_nat(t, %{}, ctx, fuel - 1)
          nil -> eval_closed_nat_def(x, [], env, ctx, fuel - 1)
          _ -> :error
        end

      {:def, x} ->
        eval_closed_nat_def(x, [], env, ctx, fuel - 1)

      {:mnat, scrut, _mx, _mot, z, y, s} ->
        case eval_closed_nat(scrut, env, ctx, fuel - 1) do
          {:ok, 0} ->
            eval_closed_nat(z, env, ctx, fuel - 1)

          {:ok, n} when n > 0 ->
            eval_closed_nat(s, Map.put(env, y, {:nat_val, n - 1}), ctx, fuel - 1)

          :error ->
            :error
        end

      {:word, :ton, [arg]} ->
        case eval_closed_word(arg, env, ctx, fuel - 1) do
          {:ok, k, n} -> {:ok, Word.residue(k, n)}
          :error -> :error
        end

      {:app, _, _} = app ->
        {head, args} = app_spine(app)

        case strip_ann(head) do
          {:var, name} ->
            if Map.has_key?(env, name) do
              :error
            else
              eval_closed_nat_def(name, args, env, ctx, fuel - 1)
            end

          {:def, name} ->
            eval_closed_nat_def(name, args, env, ctx, fuel - 1)

          {:lam, _, _, _, _} = lam ->
            eval_closed_nat_lam(lam, args, env, env, ctx, fuel - 1)

          _ ->
            :error
        end

      _ ->
        :error
    end
  end

  defp eval_closed_nat_def("pred", [a], env, ctx, fuel) do
    if unshadowed_prelude_nat_def?(ctx, "pred") do
      with {:ok, n} <- eval_closed_nat(a, env, ctx, fuel), do: {:ok, max(n - 1, 0)}
    else
      eval_closed_nat_user_def("pred", [a], env, ctx, fuel)
    end
  end

  defp eval_closed_nat_def("plus", [a, b], env, ctx, fuel) do
    if unshadowed_prelude_nat_def?(ctx, "plus") do
      with {:ok, x} <- eval_closed_nat(a, env, ctx, fuel),
           {:ok, y} <- eval_closed_nat(b, env, ctx, fuel),
           do: {:ok, x + y}
    else
      eval_closed_nat_user_def("plus", [a, b], env, ctx, fuel)
    end
  end

  defp eval_closed_nat_def(name, args, env, ctx, fuel) do
    eval_closed_nat_user_def(name, args, env, ctx, fuel)
  end

  defp unshadowed_prelude_nat_def?(ctx, name) when name in ["pred", "plus"] do
    case Map.get(ctx.defs, name) do
      %{prelude: true} ->
        true

      nil ->
        not Enum.any?(ctx.book, fn d ->
          Map.get(d, :kind) != :doc and Map.get(d, :name) == name and
            not Map.get(d, :prelude, false)
        end)

      _ ->
        false
    end
  end

  defp eval_closed_nat_user_def(name, args, caller_env, ctx, fuel) do
    case Map.get(ctx.defs, name) do
      %{body: body} ->
        eval_closed_nat_lam(body, args, caller_env, %{}, ctx, fuel - 1)

      _ ->
        :error
    end
  end

  defp eval_closed_nat_lam(_body, _args, _caller_env, _body_env, _ctx, fuel) when fuel <= 0,
    do: :error

  defp eval_closed_nat_lam(body, [], _caller_env, body_env, ctx, fuel) do
    eval_closed_nat(body, body_env, ctx, fuel)
  end

  defp eval_closed_nat_lam(body, [arg | rest], caller_env, body_env, ctx, fuel) do
    case strip_ann(body) do
      {:lam, q, dom, x, inner} ->
        cond do
          erased_qty?(q) ->
            val =
              if type_type?(dom) do
                {:type_val, subst_type_ast(arg, caller_env)}
              else
                case eval_closed_nat(arg, caller_env, ctx, fuel - 1) do
                  {:ok, n} -> {:nat_val, n}
                  :error -> :erased_val
                end
              end

            eval_closed_nat_lam(
              inner,
              rest,
              caller_env,
              bind_telescope_var(body_env, x, val),
              ctx,
              fuel - 1
            )

          type_type?(dom) ->
            val = {:type_val, subst_type_ast(arg, caller_env)}

            eval_closed_nat_lam(
              inner,
              rest,
              caller_env,
              bind_telescope_var(body_env, x, val),
              ctx,
              fuel - 1
            )

          true ->
            with {:ok, n} <- eval_closed_nat(arg, caller_env, ctx, fuel - 1) do
              eval_closed_nat_lam(
                inner,
                rest,
                caller_env,
                bind_telescope_var(body_env, x, {:nat_val, n}),
                ctx,
                fuel - 1
              )
            end
        end

      _ ->
        :error
    end
  end

  defp eval_closed_word(ast, env, ctx, fuel) do
    case strip_ann(ast) do
      {:word, {:lit, k, n}, []} ->
        {:ok, k, Word.residue(k, n)}

      {:word, {:of, k}, [nat_ast]} ->
        with {:ok, n} <- eval_closed_nat(nat_ast, env, ctx, fuel) do
          {:ok, k, Word.residue(k, n)}
        end

      _ ->
        :error
    end
  end

  # ---------------------------------------------------------------------
  # Lowering each exported run to a combinational Verilog module
  # ---------------------------------------------------------------------

  defp lower_all_targets(targets, ctx) do
    Enum.reduce(targets, {%{}, %{}}, fn d, {results, faults} ->
      if Map.has_key?(ctx.sig_faults, d.name) do
        {results, faults}
      else
        case lower_target(d, Map.fetch!(ctx.sigs, d.name), ctx) do
          {:ok, mod} ->
            {Map.put(results, d.name, mod), faults}

          {:ref, _callee} ->
            # Caller references an already-refused exported run; the callee
            # carries the root reason in book order.
            {results, faults}

          {:error, reason} ->
            {results, Map.put(faults, d.name, reason)}
        end
      end
    end)
  end

  defp lower_target(d, sig, ctx) do
    try do
      st = %{
        next_wire: 0,
        next_inst: 0,
        decls: [],
        stmts: [],
        deps: MapSet.new(),
        root: d.name,
        stack: [{d.name, initial_vec_lens(sig.params)}],
        depth: 0
      }

      {env, inner_body, st} = bind_root_params(d.type, d.body, sig.params, st)
      {val, st} = eval(inner_body, env, sig.ret, ctx, st)
      {out_expr, st} = materialize(val, sig.ret, ctx, st)

      {:ok,
       %{
         name: d.name,
         mod_name: sig.mod_name,
         params: sig.params,
         ret: sig.ret,
         decls: Enum.reverse(st.decls),
         stmts: Enum.reverse(st.stmts),
         out_expr: out_expr,
         deps: st.deps
       }}
    catch
      {:vscope, reason} -> {:error, reason}
      {:vref, callee} -> {:ref, callee}
    end
  end

  defp initial_vec_lens(params) do
    Enum.flat_map(params, fn
      {_x, _p, {:vec, _name, _elem, len}} -> [len]
      _ -> []
    end)
  end

  defp bind_root_params(ty, body, sig_params, st) do
    {env, inner, st} = peel_root(ty, body, sig_params, %{}, st)
    {env, inner, st}
  end

  defp peel_root({:pi, q, _dom, x, b}, body, sig_params, env, st) do
    case strip_ann(body) do
      {:lam, q2, _ldom, lx, lbody} ->
        if erased_qty?(q) or erased_qty?(q2) do
          peel_root(b, lbody, sig_params, Map.put(env, lx, :erased_val), st)
        else
          [{_sx, port_name, pty} | rest_params] = sig_params
          {pval, st} = unpack_port(port_name, pty, st)
          peel_root(b, lbody, rest_params, Map.put(env, lx, pval), st)
        end

      _ ->
        # Eta-short body (e.g. `def f : run U32 -> U32 := g`)
        if erased_qty?(q) do
          peel_root(b, {:app, body, {:var, x}}, sig_params, Map.put(env, x, :erased_val), st)
        else
          [{_sx, port_name, pty} | rest_params] = sig_params
          {pval, st} = unpack_port(port_name, pty, st)
          fresh_x = "__root_arg_#{length(sig_params)}"

          peel_root(
            b,
            {:app, body, {:var, fresh_x}},
            rest_params,
            Map.put(env, fresh_x, pval),
            st
          )
        end
    end
  end

  defp peel_root(_ret_ty, body, [], env, st), do: {env, body, st}

  defp unpack_port(port_name, {:vec, dname, elem_ty, len}, st) do
    unpack_vec_wire(port_name, dname, elem_ty, len, st)
  end

  defp unpack_port(port_name, ty, st) do
    {{:hw, ty, port_name}, st}
  end

  defp unpack_vec_wire(_wire, dname, elem_ty, 0, st) do
    {{:vec_val, dname, elem_ty, []}, st}
  end

  defp unpack_vec_wire(wire, dname, elem_ty, len, st) when len > 0 do
    {w_vec, st} = ensure_wire(wire, {:vec, dname, elem_ty, len}, st)
    ew = bit_width(elem_ty)
    total_w = len * ew

    {elems, st} =
      Enum.map_reduce(0..(len - 1), st, fn i, st_acc ->
        hi = (len - i) * ew - 1
        lo = (len - 1 - i) * ew
        slice = slice_wire(w_vec, total_w, hi, lo)
        {w, st_acc} = bind_wire(slice, elem_ty, st_acc)
        unpack_port(w, elem_ty, st_acc)
      end)

    {{:vec_val, dname, elem_ty, elems}, st}
  end

  # ---------------------------------------------------------------------
  # Core evaluator / combinational circuit builder
  # ---------------------------------------------------------------------

  defp eval(term, env, expected, ctx, st) do
    case term do
      {:ann, e, ty_ast} ->
        exp =
          case resolve_type(ty_ast, env, MapSet.new(), MapSet.new(), ctx) do
            {:ok, ty} -> ty
            {:error, _} -> expected
          end

        eval(e, env, exp, ctx, st)

      {:rwt, _eq, _x, _mot, body} ->
        eval(body, env, expected, ctx, st)

      {:rwt, _eq, _mot, body} ->
        eval(body, env, expected, ctx, st)

      {:app, _, _} = app ->
        {head, args} = app_spine(app)
        eval_app(head, args, env, expected, ctx, st)

      {:var, name} ->
        eval_name(name, [], env, expected, ctx, st)

      {:def, name} ->
        eval_name(name, [], env, expected, ctx, st)

      {:lam, q, dom, x, body} ->
        {{:clo, env, x, q, dom, body}, st}

      :ze ->
        {{:nat_val, 0}, st}

      {:nat, n} when is_integer(n) and n >= 0 ->
        {{:nat_val, n}, st}

      {:su, u} ->
        {v, st} = eval(u, env, nil, ctx, st)

        case v do
          {:nat_val, n} -> {{:nat_val, n + 1}, st}
          {:ton_val, _, _} -> scope!("toNat on a runtime word is outside the Verilog fragment")
          _ -> scope!("open Nat is outside the Verilog fragment")
        end

      {:pair, a, b} ->
        {exp_a, exp_b} =
          case expected do
            {:pair, ta, tb} -> {ta, tb}
            _ -> {nil, nil}
          end

        {va, st} = eval(a, env, exp_a, ctx, st)
        {vb, st} = eval(b, env, exp_b, ctx, st)
        {{:pair_val, va, vb}, st}

      {:letp, e, a, b, body} ->
        {vp, st} = eval(e, env, nil, ctx, st)
        {{va, vb}, st} = split_pair(vp, st)
        env1 = env |> Map.put(a, va) |> Map.put(b, vb)
        eval(body, env1, expected, ctx, st)

      {:mwbool, e, _mx, mot, bs} ->
        eval_mwbool(e, mot, bs, env, expected, ctx, st)

      {:mopt, e, _mx, mot, bs} ->
        eval_mopt(e, mot, bs, env, expected, ctx, st)

      {:mdata, e, _mx, mot, bs} ->
        eval_mdata(e, mot, bs, env, expected, ctx, st)

      {:mnat, e, _mx, _mot, z, y, s} ->
        eval_mnat(e, z, y, s, env, expected, ctx, st)

      {:word, op, args} ->
        eval_word(op, args, env, expected, ctx, st)

      # Explicit named refusals for everything outside Slice 1
      {:f32, op, _} ->
        scope!("F32 #{VerilogScope.f32_op(op)} is outside the Verilog fragment")

      :f32ty ->
        scope!("F32 is outside the Verilog fragment")

      {:tensor, _, _} ->
        scope!("Tensor is outside the Verilog fragment")

      {:addt, _, _} ->
        scope!("Tensor addt is outside the Verilog fragment")

      {:packi, _, _} ->
        scope!("Tensor packI is outside the Verilog fragment")

      {:addi, _, _} ->
        scope!("legacy addi is outside the Verilog fragment")

      {:muli, _, _} ->
        scope!("legacy muli is outside the Verilog fragment")

      {:toi64, _} ->
        scope!("legacy toI64 is outside the Verilog fragment")

      {:slit, _} ->
        scope!("String is outside the Verilog fragment")

      :string ->
        scope!("String is outside the Verilog fragment")

      {:scat, _, _} ->
        scope!("strCat (String) is outside the Verilog fragment")

      {:slen, _} ->
        scope!("strLen (String) is outside the Verilog fragment")

      {:seq, _, _} ->
        scope!("strEq (String) is outside the Verilog fragment")

      {:sbytes, _} ->
        scope!("strBytes (String/Bytes) is outside the Verilog fragment")

      {:blit, _} ->
        scope!("Bytes/Slice is outside the Verilog fragment")

      :bytes ->
        scope!("Bytes is outside the Verilog fragment")

      :slice ->
        scope!("Slice is outside the Verilog fragment")

      {:bcat, _, _} ->
        scope!("bytesCat (Bytes/Slice) is outside the Verilog fragment")

      {tag, _} when tag in [:blen, :xlen] ->
        scope!("bytesLen/sliceLen (Bytes/Slice) is outside the Verilog fragment")

      {tag, _, _} when tag in [:beq, :xeq] ->
        scope!("bytesEq/sliceEq (Bytes/Slice) is outside the Verilog fragment")

      {:bsub, _, _, _} ->
        scope!("slice (Bytes/Slice) is outside the Verilog fragment")

      {tag, _, _} when tag in [:bget, :aget] ->
        scope!("sliceGet/bytesGet (Bytes/Slice) is outside the Verilog fragment")

      {:bunc, _} ->
        scope!("sliceUncons (Bytes/Slice) is outside the Verilog fragment")

      {:btil, _, _} ->
        scope!("sliceUntil (Bytes/Slice) is outside the Verilog fragment")

      {:baft, _, _} ->
        scope!("sliceAfter (Bytes/Slice) is outside the Verilog fragment")

      {tag, _, _, _, _} when tag in [:bfold, :afold] ->
        scope!("sliceFold/bytesFold (Bytes/Slice) is outside the Verilog fragment")

      {:stream, _} ->
        scope!("streams are outside the Verilog fragment")

      {:nu, _, _} ->
        scope!("streams are outside the Verilog fragment")

      {:nu, _} ->
        scope!("streams are outside the Verilog fragment")

      {:unf, _, _} ->
        scope!("streams (unfold) are outside the Verilog fragment")

      {:ucons, _} ->
        scope!("streams (uncons) are outside the Verilog fragment")

      {:always, _, _, _} ->
        scope!("streams (Always) are outside the Verilog fragment")

      {:bisim, _, _} ->
        scope!("streams (bisim) are outside the Verilog fragment")

      :atom ->
        scope!("Atom is outside the Verilog fragment")

      {:atom, _} ->
        scope!("Atom is outside the Verilog fragment")

      {:matom, _, _, _, _} ->
        scope!("Atom match is outside the Verilog fragment")

      :one ->
        scope!("Unit is outside the Verilog fragment")

      :unit ->
        scope!("Unit is outside the Verilog fragment")

      {:munit, _, _, _, _} ->
        scope!("Unit match is outside the Verilog fragment")

      :empty ->
        scope!("Empty is outside the Verilog fragment")

      {:memp, _, _, _} ->
        scope!("Empty / abort is outside the Verilog fragment")

      :rfl ->
        scope!("refl is outside the Verilog fragment")

      {:idt, _, _, _} ->
        scope!("identity type is outside the Verilog fragment")

      :typ ->
        scope!("Type is outside the Verilog fragment")

      {:pi, _, _, _, _} ->
        scope!("function type (closures are outside the Verilog fragment)")

      {:hole, _} ->
        scope!("hole is outside the Verilog fragment")

      other ->
        scope!("unsupported term #{inspect(other)}")
    end
  end

  # ---------------------------------------------------------------------
  # Application, beta-reduction, module instantiation, and unrolling
  # ---------------------------------------------------------------------

  defp eval_app(head, args, env, expected, ctx, st) do
    case strip_ann(head) do
      {:var, name} ->
        eval_name(name, args, env, expected, ctx, st)

      {:def, name} ->
        eval_name(name, args, env, expected, ctx, st)

      {:lam, q, dom, x, body} ->
        eval_beta_spine({:lam, q, dom, x, body}, args, env, env, expected, ctx, st)

      other ->
        {fv, st} = eval(other, env, nil, ctx, st)
        apply_closure_spine(fv, args, env, expected, ctx, st)
    end
  end

  defp eval_beta_spine(
         {:lam, q, dom, x, body},
         [arg | rest],
         caller_env,
         lam_env,
         expected,
         ctx,
         st
       ) do
    {val, st} = eval_binder_arg(q, dom, arg, caller_env, lam_env, ctx, st)
    lam_env1 = Map.put(lam_env, x, val)

    case rest do
      [] ->
        eval(body, lam_env1, expected, ctx, st)

      _ ->
        case strip_ann(body) do
          {:lam, _, _, _, _} = inner_lam ->
            eval_beta_spine(inner_lam, rest, caller_env, lam_env1, expected, ctx, st)

          _ ->
            {fv, st} = eval(body, lam_env1, nil, ctx, st)
            apply_closure_spine(fv, rest, caller_env, expected, ctx, st)
        end
    end
  end

  defp apply_closure_spine(val, [], _caller_env, _expected, _ctx, st), do: {val, st}

  defp apply_closure_spine(
         {:clo, cenv, x, q, dom, body},
         [arg | rest],
         caller_env,
         expected,
         ctx,
         st
       ) do
    {aval, st} = eval_binder_arg(q, dom, arg, caller_env, cenv, ctx, st)
    cenv1 = Map.put(cenv, x, aval)

    case rest do
      [] ->
        eval(body, cenv1, expected, ctx, st)

      _ ->
        {next_fn, st} = eval(body, cenv1, nil, ctx, st)
        apply_closure_spine(next_fn, rest, caller_env, expected, ctx, st)
    end
  end

  defp apply_closure_spine(_val, _args, _caller_env, _expected, _ctx, _st) do
    scope!("closures are outside the Verilog fragment")
  end

  defp eval_binder_arg(q, dom, arg, caller_env, dom_env, ctx, st) do
    cond do
      erased_qty?(q) ->
        if type_type?(dom) do
          {{:type_val, subst_type_ast(arg, caller_env)}, st}
        else
          case eval_closed_nat(arg, caller_env, ctx) do
            {:ok, n} -> {{:nat_val, n}, st}
            :error -> {:erased_val, st}
          end
        end

      type_type?(dom) ->
        {{:type_val, subst_type_ast(arg, caller_env)}, st}

      true ->
        arg_exp =
          case resolve_type(dom, dom_env, MapSet.new(), MapSet.new(), ctx) do
            {:ok, ty} -> ty
            {:error, _} -> nil
          end

        eval(arg, caller_env, arg_exp, ctx, st)
    end
  end

  defp eval_telescope_args(pis, args, caller_env, tenv, ctx, st) do
    {rev_vals, final_tenv, final_st} =
      pis
      |> Enum.zip(args)
      |> Enum.reduce({[], tenv, st}, fn {{q, dom, x}, arg_ast}, {vacc, tacc, sacc} ->
        {val, sacc1} = eval_binder_arg(q, dom, arg_ast, caller_env, tacc, ctx, sacc)
        tacc1 = bind_telescope_var(tacc, x, val)
        {[val | vacc], tacc1, sacc1}
      end)

    {Enum.reverse(rev_vals), final_tenv, final_st}
  end

  defp bind_telescope_var(tenv, x, val) when is_binary(x) and x != "" and x != "_",
    do: Map.put(tenv, x, val)

  defp bind_telescope_var(tenv, _x, _val), do: tenv

  defp eval_name(name, args, env, expected, ctx, st) do
    cond do
      Map.has_key?(env, name) ->
        v = Map.fetch!(env, name)

        case args do
          [] -> {v, st}
          _ -> apply_closure_spine(v, args, env, expected, ctx, st)
        end

      Map.has_key?(ctx.ctors, name) ->
        {dname, d, ctor} = Map.fetch!(ctx.ctors, name)
        eval_ctor(dname, d, ctor, args, env, expected, ctx, st)

      Map.has_key?(ctx.defs, name) ->
        eval_def_call(Map.fetch!(ctx.defs, name), args, env, expected, ctx, st)

      true ->
        scope!("unresolved name #{name}")
    end
  end

  # ---------------------------------------------------------------------
  # Constructors (enum, single-constructor record, static Vec, compile-time data)
  # ---------------------------------------------------------------------

  defp eval_ctor(dname, d, ctor, args, env, expected, ctx, st) do
    cond do
      Map.has_key?(ctx.vec_specs, dname) ->
        eval_vec_ctor(Map.fetch!(ctx.vec_specs, dname), ctor, args, env, expected, ctx, st)

      enum_data?(d) ->
        if args == [] do
          names = Enum.map(d.ctors, & &1.name)
          idx = Enum.find_index(names, &(&1 == ctor.name))
          w = tag_bits(length(names))
          {{:hw, {:enum, dname, names, w}, verilog_lit(w, idx)}, st}
        else
          # All-nullary enum with erased args only
          {pis, _} = split_telescope(ctor.type)

          if length(args) == length(pis) and Enum.all?(pis, fn {q, _, _} -> erased_qty?(q) end) do
            names = Enum.map(d.ctors, & &1.name)
            idx = Enum.find_index(names, &(&1 == ctor.name))
            w = tag_bits(length(names))
            {{:hw, {:enum, dname, names, w}, verilog_lit(w, idx)}, st}
          else
            scope!("unexpected constructor arguments for #{ctor.name}")
          end
        end

      true ->
        {pis, _ret} = split_telescope(ctor.type)

        if length(args) < length(pis) do
          scope!(
            "partially applied constructor #{ctor.name} (closures are outside the Verilog fragment)"
          )
        else
          {ctor_args, extra_args} = Enum.split(args, length(pis))
          field_exps = expected_record_field_types(expected, dname, length(pis))

          {live_vals, st} =
            eval_ctor_fields(pis, ctor_args, field_exps, env, %{}, ctx, st, [])

          val = {:con_val, dname, ctor.name, live_vals}

          case extra_args do
            [] -> {val, st}
            _ -> apply_closure_spine(val, extra_args, env, expected, ctx, st)
          end
        end
    end
  end

  defp expected_record_field_types({:record, dname, _c, _live, mask, _w}, dname, _n) do
    Enum.map(mask, fn
      :erased -> nil
      {:live, _fname, fty} -> fty
    end)
  end

  defp expected_record_field_types(_expected, _dname, n), do: List.duplicate(nil, n)

  defp eval_ctor_fields([], [], [], _caller_env, _ctor_tenv, _ctx, st, acc),
    do: {Enum.reverse(acc), st}

  defp eval_ctor_fields(
         [{q, dom, x} | rest_pis],
         [arg | rest_args],
         [fexp | rest_exps],
         caller_env,
         ctor_tenv,
         ctx,
         st,
         acc
       ) do
    if erased_qty?(q) do
      {v, st} = eval_binder_arg(q, dom, arg, caller_env, ctor_tenv, ctx, st)
      ctor_tenv1 = bind_telescope_var(ctor_tenv, x, v)

      eval_ctor_fields(
        rest_pis,
        rest_args,
        rest_exps,
        caller_env,
        ctor_tenv1,
        ctx,
        st,
        acc
      )
    else
      exp =
        fexp ||
          case resolve_type(dom, ctor_tenv, MapSet.new(), MapSet.new(), ctx) do
            {:ok, ty} -> ty
            {:error, _} -> nil
          end

      {v, st} = eval(arg, caller_env, exp, ctx, st)
      ctor_tenv1 = bind_telescope_var(ctor_tenv, x, v)

      eval_ctor_fields(
        rest_pis,
        rest_args,
        rest_exps,
        caller_env,
        ctor_tenv1,
        ctx,
        st,
        [v | acc]
      )
    end
  end

  defp eval_vec_ctor(spec, ctor, args, env, expected, ctx, st) do
    elem_exp =
      case expected do
        {:vec, _, ety, _} -> ety
        _ -> nil
      end

    cond do
      ctor.name == spec.nil_ctor ->
        {{:vec_val, spec.name, elem_exp, []}, st}

      ctor.name == spec.cons_ctor ->
        if length(args) != length(spec.cons_roles) do
          scope!("partially applied vector constructor #{ctor.name}")
        end

        {elem_val, tail_val, st} =
          spec.cons_roles
          |> Enum.zip(args)
          |> Enum.reduce({nil, nil, st}, fn
            {:elem, a}, {_ev, tv, st_acc} ->
              {v, st_acc} = eval(a, env, elem_exp, ctx, st_acc)
              {v, tv, st_acc}

            {:tail, a}, {ev, _tv, st_acc} ->
              tail_exp =
                case expected do
                  {:vec, dn, ety, l} when l > 0 -> {:vec, dn, ety, l - 1}
                  _ -> nil
                end

              {v, st_acc} = eval(a, env, tail_exp, ctx, st_acc)
              {ev, v, st_acc}

            {:len, _a}, acc ->
              acc

            {:erased, _a}, acc ->
              acc
          end)

        case tail_val do
          {:vec_val, dname, tail_elem_ty, elems} ->
            ety = elem_exp || tail_elem_ty || infer_val_type(elem_val, ctx)
            {{:vec_val, dname, ety, [elem_val | elems]}, st}

          {:hw, {:vec, dname, ety, len}, wire} ->
            {{:vec_val, ^dname, ^ety, elems}, st} = unpack_vec_wire(wire, dname, ety, len, st)
            {{:vec_val, dname, ety, [elem_val | elems]}, st}

          _ ->
            scope!("vector tail in #{ctor.name} has non-static length")
        end

      true ->
        scope!("unknown vector constructor #{ctor.name}")
    end
  end

  # ---------------------------------------------------------------------
  # Function calls: instantiate exported modules or inline/unroll helpers
  # ---------------------------------------------------------------------

  defp eval_def_call(defn, args, caller_env, expected, ctx, st) do
    if Map.get(defn, :mode) != :run do
      scope!("non-run definition #{defn.name} is outside the Verilog fragment")
    end

    {pis, _ret_ast} = split_telescope(defn.type)

    cond do
      # If calling another exported target module (not self!) with exact saturated args:
      defn.name != st.root and
        MapSet.member?(ctx.target_set, defn.name) and
          length(args) >= length(pis) ->
        cond do
          Map.has_key?(ctx.sig_faults, defn.name) ->
            throw({:vref, defn.name})

          Map.has_key?(ctx.sigs, defn.name) ->
            sig = Map.fetch!(ctx.sigs, defn.name)
            {call_args, extra_args} = Enum.split(args, length(pis))
            {res, st} = emit_module_inst(sig, pis, call_args, caller_env, ctx, st)

            case extra_args do
              [] -> {res, st}
              _ -> apply_closure_spine(res, extra_args, caller_env, expected, ctx, st)
            end

          true ->
            inline_def_call(defn, pis, args, caller_env, expected, ctx, st)
        end

      true ->
        inline_def_call(defn, pis, args, caller_env, expected, ctx, st)
    end
  end

  defp emit_module_inst(sig, pis, call_args, caller_env, ctx, st) do
    live_pairs =
      pis
      |> Enum.zip(call_args)
      |> Enum.reject(fn {{q, _dom, _x}, _a} -> erased_qty?(q) end)

    {port_conns, st} =
      live_pairs
      |> Enum.zip(sig.params)
      |> Enum.map_reduce(st, fn {{_pi, arg_ast}, {_sx, port_name, pty}}, st_acc ->
        {aval, st_acc} = eval(arg_ast, caller_env, pty, ctx, st_acc)
        {expr, st_acc} = materialize(aval, pty, ctx, st_acc)
        {{port_name, expr}, st_acc}
      end)

    {out_wire, st} = alloc_wire(sig.ret, st)
    {inst_name, st} = alloc_inst(st)

    conns =
      port_conns ++ [{"muro_out", out_wire}]

    conn_lines =
      conns
      |> Enum.map_join(",\n", fn {pname, expr} -> "    .#{pname}(#{expr})" end)

    inst_stmt = "  #{sig.mod_name} #{inst_name} (\n#{conn_lines}\n  );"
    st = %{st | stmts: [inst_stmt | st.stmts], deps: MapSet.put(st.deps, sig.name)}

    unpack_port(out_wire, sig.ret, st)
  end

  defp inline_def_call(defn, pis, args, caller_env, expected, ctx, st) do
    if length(args) < length(pis) do
      # Partial application: build a compile-time closure that waits for the
      # remaining arguments (valid when consumed by higher-order combinators,
      # refused if it escapes to hardware).
      {fn_val, st} = partial_def_closure(defn, pis, args, caller_env, ctx, st)
      {fn_val, st}
    else
      {call_args, extra_args} = Enum.split(args, length(pis))

      {arg_vals, callee_tenv, st} =
        eval_telescope_args(pis, call_args, caller_env, %{}, ctx, st)

      vec_lens = collect_vec_lens(arg_vals)

      check_recursion!(defn.name, vec_lens, st)

      if st.depth >= @max_unroll_depth do
        scope!("unbounded or data-dependent recursion in #{defn.name}")
      end

      saved_stack = st.stack
      saved_depth = st.depth
      st = %{st | stack: [{defn.name, vec_lens} | st.stack], depth: st.depth + 1}

      {def_env, body} = bind_inlined_params(defn.body, pis, arg_vals, %{})
      {_pis, ret_ast} = split_telescope(defn.type)

      inner_expected =
        case extra_args do
          [] ->
            expected ||
              case resolve_type(ret_ast, callee_tenv, MapSet.new(), MapSet.new(), ctx) do
                {:ok, ty} -> ty
                {:error, _} -> nil
              end

          _ ->
            nil
        end

      {res, st} = eval(body, def_env, inner_expected, ctx, st)
      st = %{st | stack: saved_stack, depth: saved_depth}

      case extra_args do
        [] -> {res, st}
        _ -> apply_closure_spine(res, extra_args, caller_env, expected, ctx, st)
      end
    end
  end

  defp partial_def_closure(defn, pis, given_args, caller_env, ctx, st) do
    {given_pis, rem_pis} = Enum.split(pis, length(given_args))

    {given_vals, given_tenv, st} =
      eval_telescope_args(given_pis, given_args, caller_env, %{}, ctx, st)

    # Synthesize nested lambdas calling defn on the bound + remaining args.
    {env0, given_var_asts} =
      given_vals
      |> Enum.with_index()
      |> Enum.reduce({%{}, []}, fn {val, i}, {eacc, aacc} ->
        vname = "__parg_#{i}"
        {Map.put(eacc, vname, val), aacc ++ [{:var, vname}]}
      end)

    {rev_rem_vars, _subst} =
      rem_pis
      |> Enum.with_index()
      |> Enum.reduce({[], given_tenv}, fn {{q, dom, x}, i}, {vacc, subst} ->
        vname = "__rarg_#{i}"
        dom1 = subst_type_ast(dom, subst)
        subst1 = bind_telescope_var(subst, x, {:type_val, {:var, vname}})
        {[{q, dom1, vname} | vacc], subst1}
      end)

    rem_vars = Enum.reverse(rev_rem_vars)

    call_ast =
      Enum.reduce(
        given_var_asts ++ Enum.map(rem_vars, fn {_, _, n} -> {:var, n} end),
        {:def, defn.name},
        fn a, f ->
          {:app, f, a}
        end
      )

    lam_ast =
      Enum.reduce(Enum.reverse(rem_vars), call_ast, fn {q, dom, n}, acc ->
        {:lam, q, dom, n, acc}
      end)

    {:lam, q, dom, x, body} = lam_ast
    {{:clo, env0, x, q, dom, body}, st}
  end

  defp bind_inlined_params(body, [], [], env), do: {env, body}

  defp bind_inlined_params(body, [{_q, _dom, x} | rest_pis], [val | rest_vals], env) do
    case strip_ann(body) do
      {:lam, _q2, _ldom, lx, lbody} ->
        bind_inlined_params(lbody, rest_pis, rest_vals, Map.put(env, lx, val))

      _ ->
        # Eta-short helper body
        vname = "__inl_#{length(rest_pis)}_#{x}"

        bind_inlined_params(
          {:app, body, {:var, vname}},
          rest_pis,
          rest_vals,
          Map.put(env, vname, val)
        )
    end
  end

  defp collect_vec_lens(vals) do
    Enum.flat_map(vals, fn
      {:vec_val, _dname, _ety, elems} -> [length(elems)]
      {:hw, {:vec, _dname, _ety, len}, _w} -> [len]
      _ -> []
    end)
  end

  # A recursive call to `name` already on the call stack is allowed ONLY when
  # it carries a statically sized vector argument whose length strictly shrank
  # compared to the previous frame for `name`.
  defp check_recursion!(name, vec_lens, st) do
    case Enum.find(st.stack, fn {fname, _lens} -> fname == name end) do
      nil ->
        :ok

      {^name, prev_lens} ->
        if strictly_smaller_vec?(vec_lens, prev_lens) do
          :ok
        else
          scope!("unbounded or data-dependent recursion in #{name}")
        end
    end
  end

  defp strictly_smaller_vec?(cur, prev) when cur != [] and length(cur) == length(prev) do
    pairs = Enum.zip(cur, prev)
    Enum.all?(pairs, fn {c, p} -> c <= p end) and Enum.any?(pairs, fn {c, p} -> c < p end)
  end

  defp strictly_smaller_vec?(_, _), do: false

  # ---------------------------------------------------------------------
  # Word operations (wrapping, bitwise, comparisons, guarded shifts, casts, checked)
  # ---------------------------------------------------------------------

  defp eval_word({:lit, k, n}, [], _env, _expected, _ctx, st) do
    {{:lit_word, k, Word.residue(k, n)}, st}
  end

  defp eval_word(true, [], _env, _expected, _ctx, st), do: {{:lit_bool, true}, st}
  defp eval_word(false, [], _env, _expected, _ctx, st), do: {{:lit_bool, false}, st}

  defp eval_word(:none, [], _env, expected, _ctx, st) do
    case expected do
      {:opt, inner} -> {{:opt_val, :none, inner}, st}
      _ -> scope!("wnone requires an Opt expected type")
    end
  end

  defp eval_word(:some, [arg], env, expected, ctx, st) do
    inner_exp =
      case expected do
        {:opt, inner} -> inner
        _ -> nil
      end

    {v, st} = eval(arg, env, inner_exp, ctx, st)
    {{:opt_val, :some, v}, st}
  end

  defp eval_word({:of, k}, [arg], env, _expected, ctx, st) do
    {v, st} = eval(arg, env, nil, ctx, st)

    case v do
      {:nat_val, n} ->
        {{:lit_word, k, Word.residue(k, n)}, st}

      {:ton_val, src_k, src_expr} ->
        emit_cast(src_k, k, src_expr, st)

      _ ->
        scope!("#{VerilogScope.word_name(k)} of an open Nat is outside the Verilog fragment")
    end
  end

  defp eval_word(:ton, [arg], env, _expected, ctx, st) do
    {v, st} = eval(arg, env, nil, ctx, st)

    case v do
      {:lit_word, k, n} ->
        {{:nat_val, Word.residue(k, n)}, st}

      {:hw, k, expr} when k in [:u8, :u32, :u64, :i64] ->
        {w, st} = ensure_wire(expr, k, st)
        {{:ton_val, k, w}, st}

      _ ->
        scope!("toNat is outside the Verilog fragment")
    end
  end

  defp eval_word({:cast, dst_k}, [arg], env, _expected, ctx, st) do
    {v, st} = eval(arg, env, nil, ctx, st)

    case v do
      {:lit_word, _src_k, n} ->
        {{:lit_word, dst_k, Word.cast(dst_k, n)}, st}

      {:hw, src_k, expr} when src_k in [:u8, :u32, :u64, :i64] ->
        emit_cast(src_k, dst_k, expr, st)

      _ ->
        scope!("cast to #{VerilogScope.word_name(dst_k)} is outside the Verilog fragment")
    end
  end

  defp eval_word(:not, [arg], env, _expected, ctx, st) do
    {v, st} = eval(arg, env, nil, ctx, st)

    case v do
      {:lit_word, k, n} ->
        {{:lit_word, k, Word.bnot(k, n)}, st}

      {:hw, k, expr} when k in [:u8, :u32, :u64, :i64] ->
        {a, st} = ensure_wire(expr, k, st)
        {w, st} = bind_wire("~#{a}", k, st)
        {{:hw, k, w}, st}

      _ ->
        scope!("noti is outside the Verilog fragment")
    end
  end

  defp eval_word(op, [a_ast, b_ast], env, _expected, ctx, st)
       when op in [:add, :sub, :mul, :and, :or, :xor] do
    {va, st} = eval(a_ast, env, nil, ctx, st)
    {vb, st} = eval(b_ast, env, nil, ctx, st)

    case {va, vb} do
      {{:lit_word, k, na}, {:lit_word, k, nb}} ->
        res =
          case op do
            :add -> Word.add(k, na, nb)
            :sub -> Word.sub(k, na, nb)
            :mul -> Word.mul(k, na, nb)
            :and -> Word.band(k, na, nb)
            :or -> Word.bor(k, na, nb)
            :xor -> Word.bxor(k, na, nb)
          end

        {{:lit_word, k, res}, st}

      _ ->
        {k, ea, eb, st} = word_pair_wires(va, vb, op, st)

        vop =
          case op do
            :add -> "+"
            :sub -> "-"
            :mul -> "*"
            :and -> "&"
            :or -> "|"
            :xor -> "^"
          end

        {w, st} = bind_wire("#{ea} #{vop} #{eb}", k, st)
        {{:hw, k, w}, st}
    end
  end

  defp eval_word(op, [a_ast, b_ast], env, _expected, ctx, st) when op in [:eq, :lt, :le] do
    {va, st} = eval(a_ast, env, nil, ctx, st)
    {vb, st} = eval(b_ast, env, nil, ctx, st)

    case {va, vb} do
      {{:lit_word, k, na}, {:lit_word, k, nb}} ->
        res =
          case op do
            :eq -> Word.eq?(k, na, nb)
            :lt -> Word.lt?(k, na, nb)
            :le -> Word.le?(k, na, nb)
          end

        {{:lit_bool, res}, st}

      _ ->
        {k, ea, eb, st} = word_pair_wires(va, vb, op, st)

        rhs =
          case {op, k} do
            {:eq, _} -> "(#{ea} == #{eb})"
            {:lt, :i64} -> "($signed(#{ea}) < $signed(#{eb}))"
            {:le, :i64} -> "($signed(#{ea}) <= $signed(#{eb}))"
            {:lt, _} -> "(#{ea} < #{eb})"
            {:le, _} -> "(#{ea} <= #{eb})"
          end

        {w, st} = bind_wire(rhs, :wbool, st)
        {{:hw, :wbool, w}, st}
    end
  end

  defp eval_word(op, [x_ast, amt_ast], env, _expected, ctx, st) when op in [:shl, :shr] do
    {vx, st} = eval(x_ast, env, nil, ctx, st)
    {va, st} = eval(amt_ast, env, nil, ctx, st)

    case {vx, va} do
      {{:lit_word, k, nx}, {:nat_val, n}} ->
        res = if op == :shl, do: Word.shl(k, nx, n), else: Word.shr(k, nx, n)
        {{:lit_word, k, res}, st}

      {{:hw, k, expr}, {:nat_val, n}} when k in [:u8, :u32, :u64, :i64] ->
        emit_const_shift(op, k, expr, n, st)

      {xval, {:ton_val, ak, awire}} ->
        {k, xwire, st} = word_single_wire(xval, op, st)
        emit_dyn_shift(op, k, xwire, ak, awire, st)

      _ ->
        scope!("shift amount is not a closed numeral or word toNat")
    end
  end

  defp eval_word(op, [a_ast, b_ast], env, _expected, ctx, st) when op in [:cadd, :csub, :cmul] do
    {va, st} = eval(a_ast, env, nil, ctx, st)
    {vb, st} = eval(b_ast, env, nil, ctx, st)

    case {va, vb} do
      {{:lit_word, k, na}, {:lit_word, k, nb}} ->
        res =
          case op do
            :cadd -> Word.checked_add(k, na, nb)
            :csub -> Word.checked_sub(k, na, nb)
            :cmul -> Word.checked_mul(k, na, nb)
          end

        case res do
          {:some, n} -> {{:opt_val, :some, {:lit_word, k, n}}, st}
          :none -> {{:opt_val, :none, k}, st}
        end

      _ ->
        {k, ea, eb, st} = word_pair_wires(va, vb, op, st)
        emit_checked_arith(op, k, ea, eb, st)
    end
  end

  defp eval_word(op, [a_ast, b_ast], env, _expected, ctx, st) when op in [:div, :rem] do
    {va, st} = eval(a_ast, env, nil, ctx, st)
    {vb, st} = eval(b_ast, env, nil, ctx, st)

    case {va, vb} do
      {{:lit_word, k, na}, {:lit_word, k, nb}} ->
        res = if op == :div, do: Word.divide(k, na, nb), else: Word.remainder(k, na, nb)

        case res do
          {:some, n} -> {{:opt_val, :some, {:lit_word, k, n}}, st}
          :none -> {{:opt_val, :none, k}, st}
        end

      _ ->
        k = word_kind_of(va) || word_kind_of(vb)
        wname = if k, do: VerilogScope.word_name(k), else: "word"
        op_word = if op == :div, do: "division (divi)", else: "remainder (remi)"

        if match?({:lit_word, _, _}, vb) do
          scope!("#{wname} #{op_word} is outside the Verilog fragment")
        else
          scope!("variable #{wname} #{op_word} is outside the Verilog fragment")
        end
    end
  end

  defp eval_word(op, _args, _env, _expected, _ctx, _st) do
    scope!("word operator #{inspect(op)} is outside the Verilog fragment")
  end

  defp emit_cast(src_k, dst_k, expr, st) do
    sw = Word.bits(src_k)
    dw = Word.bits(dst_k)

    cond do
      sw == dw ->
        {{:hw, dst_k, expr}, st}

      dw < sw ->
        {w, st} = ensure_wire(expr, src_k, st)
        {out, st} = bind_wire("#{w}[#{dw - 1}:0]", dst_k, st)
        {{:hw, dst_k, out}, st}

      dw > sw ->
        {w, st} = ensure_wire(expr, src_k, st)
        pad = dw - sw
        {out, st} = bind_wire("{{#{pad}{1'b0}}, #{w}}", dst_k, st)
        {{:hw, dst_k, out}, st}
    end
  end

  defp emit_const_shift(op, k, expr, n, st) do
    w = Word.bits(k)

    cond do
      n == 0 ->
        {{:hw, k, expr}, st}

      n >= w and op == :shr and k == :i64 ->
        {x, st} = ensure_wire(expr, k, st)
        {out, st} = bind_wire("{64{#{x}[63]}}", k, st)
        {{:hw, k, out}, st}

      n >= w ->
        {{:lit_word, k, 0}, st}

      op == :shl ->
        {x, st} = ensure_wire(expr, k, st)
        hi = w - 1 - n
        part = if hi == 0, do: "#{x}[0]", else: "#{x}[#{hi}:0]"
        zeros = if n == 1, do: "1'b0", else: "{#{n}{1'b0}}"
        {out, st} = bind_wire("{#{part}, #{zeros}}", k, st)
        {{:hw, k, out}, st}

      op == :shr and k == :i64 ->
        {x, st} = ensure_wire(expr, k, st)
        part = if n == 63, do: "#{x}[63]", else: "#{x}[63:#{n}]"
        fill = if n == 1, do: "#{x}[63]", else: "{#{n}{#{x}[63]}}"
        {out, st} = bind_wire("{#{fill}, #{part}}", k, st)
        {{:hw, k, out}, st}

      op == :shr ->
        {x, st} = ensure_wire(expr, k, st)
        part = if n == w - 1, do: "#{x}[#{w - 1}]", else: "#{x}[#{w - 1}:#{n}]"
        zeros = if n == 1, do: "1'b0", else: "{#{n}{1'b0}}"
        {out, st} = bind_wire("{#{zeros}, #{part}}", k, st)
        {{:hw, k, out}, st}
    end
  end

  defp emit_dyn_shift(op, k, xwire, ak, awire, st) do
    w = Word.bits(k)
    aw = Word.bits(ak)
    sbits = shift_index_bits(w)
    w_lit = "#{aw}'d#{w}"
    amt_slice = "#{awire}[#{sbits - 1}:0]"

    case {op, k} do
      {:shl, _} ->
        {sh, st} = bind_wire("(#{xwire} << #{amt_slice})", k, st)
        {out, st} = bind_wire("(#{awire} >= #{w_lit}) ? #{verilog_lit(w, 0)} : #{sh}", k, st)
        {{:hw, k, out}, st}

      {:shr, :i64} ->
        {sh_s, st} = bind_signed_wire("$signed(#{xwire}) >>> #{amt_slice}", 64, st)

        {out, st} =
          bind_wire("(#{awire} >= #{w_lit}) ? {64{#{xwire}[63]}} : $unsigned(#{sh_s})", :i64, st)

        {{:hw, :i64, out}, st}

      {:shr, _} ->
        {sh, st} = bind_wire("(#{xwire} >> #{amt_slice})", k, st)
        {out, st} = bind_wire("(#{awire} >= #{w_lit}) ? #{verilog_lit(w, 0)} : #{sh}", k, st)
        {{:hw, k, out}, st}
    end
  end

  defp shift_index_bits(8), do: 3
  defp shift_index_bits(32), do: 5
  defp shift_index_bits(64), do: 6

  defp emit_checked_arith(:cadd, :i64, ea, eb, st) do
    {sum, st} = bind_wire("#{ea} + #{eb}", :i64, st)
    {ovf, st} = bind_wire("(#{ea}[63] == #{eb}[63]) && (#{sum}[63] != #{ea}[63])", :wbool, st)
    {out, st} = bind_wire("#{ovf} ? #{verilog_lit(65, 0)} : {1'b1, #{sum}}", {:opt, :i64}, st)
    {{:hw, {:opt, :i64}, out}, st}
  end

  defp emit_checked_arith(:cadd, k, ea, eb, st) do
    w = Word.bits(k)
    {wide, st} = bind_raw_wire("{1'b0, #{ea}} + {1'b0, #{eb}}", w + 1, st)

    {out, st} =
      bind_wire(
        "#{wide}[#{w}] ? #{verilog_lit(w + 1, 0)} : {1'b1, #{wide}[#{w - 1}:0]}",
        {:opt, k},
        st
      )

    {{:hw, {:opt, k}, out}, st}
  end

  defp emit_checked_arith(:csub, :i64, ea, eb, st) do
    {diff, st} = bind_wire("#{ea} - #{eb}", :i64, st)
    {ovf, st} = bind_wire("(#{ea}[63] != #{eb}[63]) && (#{diff}[63] != #{ea}[63])", :wbool, st)
    {out, st} = bind_wire("#{ovf} ? #{verilog_lit(65, 0)} : {1'b1, #{diff}}", {:opt, :i64}, st)
    {{:hw, {:opt, :i64}, out}, st}
  end

  defp emit_checked_arith(:csub, k, ea, eb, st) do
    w = Word.bits(k)
    {ok, st} = bind_wire("(#{ea} >= #{eb})", :wbool, st)
    {diff, st} = bind_wire("#{ea} - #{eb}", k, st)
    {out, st} = bind_wire("#{ok} ? {1'b1, #{diff}} : #{verilog_lit(w + 1, 0)}", {:opt, k}, st)
    {{:hw, {:opt, k}, out}, st}
  end

  defp emit_checked_arith(:cmul, :i64, ea, eb, st) do
    {ext_a, st} = bind_signed_wire("$signed({{64{#{ea}[63]}}, #{ea}})", 128, st)
    {ext_b, st} = bind_signed_wire("$signed({{64{#{eb}[63]}}, #{eb}})", 128, st)
    {prod_s, st} = bind_signed_wire("#{ext_a} * #{ext_b}", 128, st)
    {prod, st} = bind_raw_wire("$unsigned(#{prod_s})", 128, st)
    {ok, st} = bind_wire("(#{prod}[127:64] == {64{#{prod}[63]}})", :wbool, st)

    {out, st} =
      bind_wire("#{ok} ? {1'b1, #{prod}[63:0]} : #{verilog_lit(65, 0)}", {:opt, :i64}, st)

    {{:hw, {:opt, :i64}, out}, st}
  end

  defp emit_checked_arith(:cmul, k, ea, eb, st) do
    w = Word.bits(k)
    {prod, st} = bind_raw_wire("{{#{w}{1'b0}}, #{ea}} * {{#{w}{1'b0}}, #{eb}}", 2 * w, st)
    {ok, st} = bind_wire("(#{prod}[#{2 * w - 1}:#{w}] == #{verilog_lit(w, 0)})", :wbool, st)

    {out, st} =
      bind_wire("#{ok} ? {1'b1, #{prod}[#{w - 1}:0]} : #{verilog_lit(w + 1, 0)}", {:opt, k}, st)

    {{:hw, {:opt, k}, out}, st}
  end

  defp word_pair_wires(va, vb, op, st) do
    ka = word_kind_of(va)
    kb = word_kind_of(vb)

    if ka != nil and ka == kb do
      {ea, st} = materialize_word_wire(va, ka, st)
      {eb, st} = materialize_word_wire(vb, ka, st)
      {ka, ea, eb, st}
    else
      scope!("word operator #{op} expects matching fixed-width words")
    end
  end

  defp word_single_wire(v, op, st) do
    case word_kind_of(v) do
      nil ->
        scope!("word operator #{op} expects a fixed-width word")

      k ->
        {w, st} = materialize_word_wire(v, k, st)
        {k, w, st}
    end
  end

  defp word_kind_of({:lit_word, k, _}) when k in [:u8, :u32, :u64, :i64], do: k
  defp word_kind_of({:hw, k, _}) when k in [:u8, :u32, :u64, :i64], do: k
  defp word_kind_of(_), do: nil

  defp materialize_word_wire({:lit_word, k, n}, k, st) do
    bind_wire(verilog_lit(Word.bits(k), n), k, st)
  end

  defp materialize_word_wire({:hw, k, expr}, k, st) do
    ensure_wire(expr, k, st)
  end

  # ---------------------------------------------------------------------
  # Pattern matching (WBool, Opt, all-nullary data, records, static Vec)
  # ---------------------------------------------------------------------

  defp eval_mwbool(
         scrut_ast,
         mot,
         [{"wtrue", [], t_ast}, {"wfalse", [], f_ast}],
         env,
         expected,
         ctx,
         st
       ) do
    res_ty = resolve_motive(mot, env, expected, ctx)
    {sv, st} = eval(scrut_ast, env, :wbool, ctx, st)

    case sv do
      {:lit_bool, true} ->
        # Validate the untaken branch without emitting dead wires.
        _ = eval(f_ast, env, res_ty, ctx, st)
        eval(t_ast, env, res_ty, ctx, st)

      {:lit_bool, false} ->
        _ = eval(t_ast, env, res_ty, ctx, st)
        eval(f_ast, env, res_ty, ctx, st)

      {:hw, :wbool, sexpr} ->
        {tv, st} = eval(t_ast, env, res_ty, ctx, st)
        {fv, st} = eval(f_ast, env, res_ty, ctx, st)
        rty = res_ty || infer_val_type(tv, ctx) || infer_val_type(fv, ctx)
        {sw, st} = ensure_wire(sexpr, :wbool, st)
        mux_values(sw, tv, fv, rty, ctx, st)

      _ ->
        scope!("WBool match scrutinee is outside the Verilog fragment")
    end
  end

  defp eval_mwbool(_scrut, _mot, _bs, _env, _expected, _ctx, _st) do
    scope!("malformed WBool match")
  end

  defp eval_mopt(
         scrut_ast,
         mot,
         [{"wsome", [y], s_ast}, {"wnone", [], n_ast}],
         env,
         expected,
         ctx,
         st
       ) do
    res_ty = resolve_motive(mot, env, expected, ctx)
    {sv, st} = eval(scrut_ast, env, nil, ctx, st)

    case sv do
      {:opt_val, :some, payload} ->
        # Check the none arm on scratch state so out-of-fragment terms cannot
        # hide behind a constant Opt scrutinee without emitting dead wires.
        _ = eval(n_ast, env, res_ty, ctx, st)
        eval(s_ast, Map.put(env, y, payload), res_ty, ctx, st)

      {:opt_val, :none, pay_ty} ->
        {zero_pay, scratch_st} = unpack_port(verilog_lit(bit_width(pay_ty), 0), pay_ty, st)
        _ = eval(s_ast, Map.put(env, y, zero_pay), res_ty, ctx, scratch_st)
        eval(n_ast, env, res_ty, ctx, st)

      {:hw, {:opt, pay_ty} = opt_ty, sexpr} ->
        pw = bit_width(pay_ty)
        total_w = pw + 1
        {sw, st} = ensure_wire(sexpr, opt_ty, st)
        valid_expr = slice_wire(sw, total_w, pw, pw)
        pay_slice = slice_wire(sw, total_w, pw - 1, 0)
        {valid_w, st} = bind_wire(valid_expr, :wbool, st)
        {pay_w, st} = bind_wire(pay_slice, pay_ty, st)
        {pay_val, st} = unpack_port(pay_w, pay_ty, st)

        {some_v, st} = eval(s_ast, Map.put(env, y, pay_val), res_ty, ctx, st)
        {none_v, st} = eval(n_ast, env, res_ty, ctx, st)
        rty = res_ty || infer_val_type(some_v, ctx) || infer_val_type(none_v, ctx)
        mux_values(valid_w, some_v, none_v, rty, ctx, st)

      _ ->
        scope!("Opt match scrutinee is outside the Verilog fragment")
    end
  end

  defp eval_mopt(_scrut, _mot, _bs, _env, _expected, _ctx, _st) do
    scope!("malformed Opt match")
  end

  defp eval_mdata(scrut_ast, mot, bs, env, expected, ctx, st) do
    res_ty = resolve_motive(mot, env, expected, ctx)
    {sv, st} = eval(scrut_ast, env, nil, ctx, st)

    case sv do
      # Statically sized vector: select ONLY the matching branch (unreachable
      # indexed branches like `| vnil => 0` in `vhead` are never evaluated).
      {:vec_val, dname, elem_ty, elems} ->
        spec = Map.fetch!(ctx.vec_specs, dname)
        eval_vec_match(spec, elem_ty, elems, bs, env, res_ty || expected, ctx, st)

      {:hw, {:vec, dname, elem_ty, len}, wire} ->
        {w, st} = ensure_wire(wire, {:vec, dname, elem_ty, len}, st)
        {{:vec_val, ^dname, ^elem_ty, elems}, st} = unpack_vec_wire(w, dname, elem_ty, len, st)
        spec = Map.fetch!(ctx.vec_specs, dname)
        eval_vec_match(spec, elem_ty, elems, bs, env, res_ty || expected, ctx, st)

      # All-nullary enum data: combinational mux chain over constructor tags.
      {:hw, {:enum, _dname, ctors, tag_w} = ety, sexpr} ->
        {sw, st} = ensure_wire(sexpr, ety, st)

        {arm_vals, st} =
          Enum.map_reduce(bs, st, fn {_cname, binders, body}, st_acc ->
            env1 = Enum.reduce(binders, env, fn b, acc -> Map.put(acc, b, :erased_val) end)
            eval(body, env1, res_ty, ctx, st_acc)
          end)

        rty = res_ty || Enum.find_value(arm_vals, &infer_val_type(&1, ctx))
        mux_enum_arms(sw, tag_w, ctors, arm_vals, rty, ctx, st)

      # Single-constructor record / unboxed data (hardware packed vector).
      {:hw, {:record, _dname, _cname, live_fields, mask, total_w} = rty, sexpr} ->
        [{_bcname, binders, body}] = bs
        {sw, st} = ensure_wire(sexpr, rty, st)
        {env1, st} = bind_record_slices(sw, total_w, live_fields, mask, binders, env, st)
        eval(body, env1, res_ty || expected, ctx, st)

      # Compile-time constructor value (e.g. `Monoid`, `Fin`, or unmaterialized record).
      {:con_val, dname, cname, live_vals} ->
        d = Map.fetch!(ctx.datas, dname)
        ctor = Enum.find(d.ctors, &(&1.name == cname))
        {pis, _} = split_telescope(ctor.type)

        case Enum.find(bs, fn {bc, _, _} -> bc == cname end) do
          {^cname, binders, body} ->
            env1 = bind_ctor_pattern(pis, binders, live_vals, env)
            eval(body, env1, res_ty || expected, ctx, st)

          nil ->
            scope!("missing match branch #{cname} for #{dname}")
        end

      _ ->
        scope!("match scrutinee is outside the Verilog fragment")
    end
  end

  defp eval_vec_match(spec, _elem_ty, [], bs, env, expected, ctx, st) do
    case Enum.find(bs, fn {cname, _, _} -> cname == spec.nil_ctor end) do
      {_, binders, body} ->
        env1 = Enum.reduce(binders, env, fn b, acc -> Map.put(acc, b, :erased_val) end)
        eval(body, env1, expected, ctx, st)

      nil ->
        scope!("missing #{spec.nil_ctor} arm for #{spec.name}")
    end
  end

  defp eval_vec_match(spec, elem_ty, [hd_val | tl_vals], bs, env, expected, ctx, st) do
    case Enum.find(bs, fn {cname, _, _} -> cname == spec.cons_ctor end) do
      {_, binders, body} ->
        tail_val = {:vec_val, spec.name, elem_ty, tl_vals}
        tail_len = length(tl_vals)

        env1 =
          spec.cons_roles
          |> Enum.zip(binders)
          |> Enum.reduce(env, fn
            {:len, b}, acc -> Map.put(acc, b, {:nat_val, tail_len})
            {:elem, b}, acc -> Map.put(acc, b, hd_val)
            {:tail, b}, acc -> Map.put(acc, b, tail_val)
            {:erased, b}, acc -> Map.put(acc, b, :erased_val)
          end)

        eval(body, env1, expected, ctx, st)

      nil ->
        scope!("missing #{spec.cons_ctor} arm for #{spec.name}")
    end
  end

  defp eval_mnat(scrut_ast, z_ast, y, s_ast, env, expected, ctx, st) do
    {sv, st} = eval(scrut_ast, env, nil, ctx, st)

    case sv do
      {:nat_val, 0} ->
        eval(z_ast, env, expected, ctx, st)

      {:nat_val, n} when n > 0 ->
        eval(s_ast, Map.put(env, y, {:nat_val, n - 1}), expected, ctx, st)

      {:ton_val, _, _} ->
        scope!("match on runtime toNat is outside the Verilog fragment")

      _ ->
        scope!("match on non-static Nat is outside the Verilog fragment")
    end
  end

  defp bind_record_slices(sw, total_w, _live_fields, mask, binders, env, st) do
    # Compute bit offsets MSB-first across live fields.
    {env1, _rem_w, st} =
      mask
      |> Enum.zip(binders)
      |> Enum.reduce({env, total_w, st}, fn
        {:erased, b}, {eacc, rem_w, sacc} ->
          {Map.put(eacc, b, :erased_val), rem_w, sacc}

        {{:live, _fname, fty}, b}, {eacc, rem_w, sacc} ->
          fw = bit_width(fty)
          hi = rem_w - 1
          lo = rem_w - fw
          slice = slice_wire(sw, total_w, hi, lo)
          {fwire, sacc} = bind_wire(slice, fty, sacc)
          {fval, sacc} = unpack_port(fwire, fty, sacc)
          {Map.put(eacc, b, fval), lo, sacc}
      end)

    {env1, st}
  end

  defp bind_ctor_pattern(pis, binders, live_vals, env) do
    {env1, []} =
      pis
      |> Enum.zip(binders)
      |> Enum.reduce({env, live_vals}, fn
        {{q, _dom, _x}, b}, {eacc, lvs} ->
          if erased_qty?(q) do
            {Map.put(eacc, b, :erased_val), lvs}
          else
            [v | rest] = lvs
            {Map.put(eacc, b, v), rest}
          end
      end)

    env1
  end

  defp mux_values(sel_wire, v_true, v_false, rty, ctx, st) do
    check_not_closure!(v_true)
    check_not_closure!(v_false)

    if rty == nil do
      scope!("cannot determine hardware bit width of match result")
    end

    {et, st} = materialize(v_true, rty, ctx, st)
    {ef, st} = materialize(v_false, rty, ctx, st)
    {w, st} = bind_wire("#{sel_wire} ? #{et} : #{ef}", rty, st)
    unpack_port(w, rty, st)
  end

  defp mux_enum_arms(_sw, _tag_w, [_only], [val], _rty, _ctx, st), do: {val, st}

  defp mux_enum_arms(sw, tag_w, ctors, arm_vals, rty, ctx, st) do
    Enum.each(arm_vals, &check_not_closure!/1)

    if rty == nil do
      scope!("cannot determine hardware bit width of match result")
    end

    {exprs, st} =
      Enum.map_reduce(arm_vals, st, fn v, sacc ->
        materialize(v, rty, ctx, sacc)
      end)

    # Chain: (sw == W'd0) ? e0 : (sw == W'd1) ? e1 : ... : e_{k-1}
    k = length(ctors)
    {init, [last]} = Enum.split(exprs, k - 1)

    rhs =
      init
      |> Enum.with_index()
      |> Enum.reverse()
      |> Enum.reduce(last, fn {expr, idx}, acc ->
        tag_lit = if tag_w == 1, do: "1'b#{idx}", else: "#{tag_w}'d#{idx}"
        "(#{sw} == #{tag_lit}) ? #{expr} : (#{acc})"
      end)

    {w, st} = bind_wire(rhs, rty, st)
    unpack_port(w, rty, st)
  end

  defp check_not_closure!({:clo, _, _, _, _, _}),
    do: scope!("closures are outside the Verilog fragment")

  defp check_not_closure!({:nat_val, _}),
    do: scope!("Nat is outside the Verilog fragment")

  defp check_not_closure!({:ton_val, _, _}),
    do: scope!("toNat on a runtime word is outside the Verilog fragment")

  defp check_not_closure!(_), do: :ok

  defp split_pair({:pair_val, va, vb}, st), do: {{va, vb}, st}

  defp split_pair({:hw, {:pair, ta, tb} = pty, expr}, st) do
    wa = bit_width(ta)
    wb = bit_width(tb)
    total_w = wa + wb
    {pw, st} = ensure_wire(expr, pty, st)
    slice_a = slice_wire(pw, total_w, total_w - 1, wb)
    slice_b = slice_wire(pw, total_w, wb - 1, 0)
    {aw, st} = bind_wire(slice_a, ta, st)
    {bw, st} = bind_wire(slice_b, tb, st)
    {va, st} = unpack_port(aw, ta, st)
    {vb, st} = unpack_port(bw, tb, st)
    {{va, vb}, st}
  end

  defp split_pair(_, _st), do: scope!("pair destructuring expects a pair")

  # ---------------------------------------------------------------------
  # Materializing values to packed Verilog wires
  # ---------------------------------------------------------------------

  defp materialize({:hw, ty, expr}, expected, _ctx, st) do
    check_expected_width!(ty, expected)
    {w, st} = ensure_wire(expr, ty, st)
    {w, st}
  end

  defp materialize({:lit_word, k, n}, expected, _ctx, st) do
    check_expected_width!(k, expected)
    {verilog_lit(Word.bits(k), n), st}
  end

  defp materialize({:lit_bool, true}, expected, _ctx, st) do
    check_expected_width!(:wbool, expected)
    {"1'b1", st}
  end

  defp materialize({:lit_bool, false}, expected, _ctx, st) do
    check_expected_width!(:wbool, expected)
    {"1'b0", st}
  end

  defp materialize({:opt_val, :none, inner_ty}, expected, _ctx, st) do
    target_inner =
      case expected do
        {:opt, exp_inner} ->
          if inner_ty != nil and bit_width(inner_ty) != bit_width(exp_inner) do
            scope!(
              "bit-width mismatch in Opt: got #{1 + bit_width(inner_ty)} bits, expected #{1 + bit_width(exp_inner)} bits"
            )
          end

          exp_inner

        nil ->
          inner_ty

        other ->
          actual_w = if inner_ty == nil, do: "unknown", else: "#{1 + bit_width(inner_ty)}"

          scope!("bit-width mismatch: got Opt (#{actual_w} bits), expected #{format_type(other)}")
      end

    if target_inner == nil do
      scope!("wnone requires an Opt expected type")
    end

    w = 1 + bit_width(target_inner)
    {verilog_lit(w, 0), st}
  end

  defp materialize({:opt_val, :some, payload}, expected, ctx, st) do
    inner_ty =
      case expected do
        {:opt, inner} ->
          inner

        nil ->
          infer_val_type(payload, ctx)

        other ->
          scope!("bit-width mismatch: got Opt, expected #{format_type(other)}")
      end

    if inner_ty == nil do
      scope!("Opt payload has no combinational Verilog layout")
    end

    {pe, st} = materialize(payload, inner_ty, ctx, st)
    {w, st} = bind_wire("{1'b1, #{pe}}", {:opt, inner_ty}, st)
    {w, st}
  end

  defp materialize({:pair_val, va, vb}, expected, ctx, st) do
    {ta, tb} =
      case expected do
        {:pair, a, b} ->
          {a, b}

        nil ->
          {infer_val_type(va, ctx), infer_val_type(vb, ctx)}

        other ->
          scope!("bit-width mismatch: got pair, expected #{format_type(other)}")
      end

    if ta == nil or tb == nil do
      scope!("pair element has no combinational Verilog layout")
    end

    {ea, st} = materialize(va, ta, ctx, st)
    {eb, st} = materialize(vb, tb, ctx, st)
    {w, st} = bind_wire("{#{ea}, #{eb}}", {:pair, ta, tb}, st)
    {w, st}
  end

  defp materialize({:vec_val, dname, _ety, []}, expected, _ctx, st) do
    case expected do
      nil ->
        {"1'b0", st}

      {:vec, ^dname, _t, 0} ->
        {"1'b0", st}

      other ->
        scope!("bit-width mismatch: got empty vector #{dname}, expected #{format_type(other)}")
    end
  end

  defp materialize({:vec_val, dname, ety, elems}, expected, ctx, st) do
    len = length(elems)

    elem_ty =
      case expected do
        {:vec, ^dname, t, ^len} ->
          t

        {:vec, exp_dname, _t, exp_len} ->
          scope!(
            "vector mismatch: got #{dname} of length #{len}, expected #{exp_dname} of length #{exp_len}"
          )

        nil ->
          ety || infer_val_type(hd(elems), ctx)

        other ->
          scope!("bit-width mismatch: got vector #{dname}, expected #{format_type(other)}")
      end

    if elem_ty == nil do
      scope!("vector element of #{dname} has no combinational Verilog layout")
    end

    {exprs, st} =
      Enum.map_reduce(elems, st, fn e, sacc ->
        materialize(e, elem_ty, ctx, sacc)
      end)

    vty = {:vec, dname, elem_ty, len}

    case exprs do
      [single] -> {single, st}
      many -> bind_wire("{#{Enum.join(many, ", ")}}", vty, st)
    end
  end

  defp materialize({:con_val, dname, cname, live_vals}, expected, ctx, st) do
    rty =
      case expected do
        {:record, ^dname, _, _, _, _} = r ->
          r

        nil ->
          infer_record_type(dname, cname, live_vals, ctx)

        other ->
          scope!("bit-width mismatch: got #{dname}, expected #{format_type(other)}")
      end

    case rty do
      {:record, ^dname, _c, live_fields, _mask, _w} ->
        if length(live_vals) != length(live_fields) do
          scope!("field count mismatch in record #{dname}")
        end

        {exprs, st} =
          live_vals
          |> Enum.zip(live_fields)
          |> Enum.map_reduce(st, fn {v, {_fname, fty}}, sacc ->
            materialize(v, fty, ctx, sacc)
          end)

        case exprs do
          [single] -> {single, st}
          many -> bind_wire("{#{Enum.join(many, ", ")}}", rty, st)
        end

      _ ->
        scope!("type #{dname} has no combinational Verilog layout")
    end
  end

  defp materialize({:clo, _, _, _, _, _}, _expected, _ctx, _st) do
    scope!("closures are outside the Verilog fragment")
  end

  defp materialize({:nat_val, _}, _expected, _ctx, _st) do
    scope!("Nat is outside the Verilog fragment")
  end

  defp materialize({:ton_val, _, _}, _expected, _ctx, _st) do
    scope!("toNat on a runtime word is outside the Verilog fragment")
  end

  defp materialize(_, _expected, _ctx, _st) do
    scope!("value has no combinational Verilog layout")
  end

  defp check_expected_width!(_actual, nil), do: :ok

  defp check_expected_width!(actual, expected) do
    aw = bit_width(actual)
    ew = bit_width(expected)

    if aw != ew do
      scope!(
        "bit-width mismatch: got #{format_type(actual)} (#{aw} bits), expected #{format_type(expected)} (#{ew} bits)"
      )
    end

    :ok
  end

  defp infer_record_type(dname, cname, live_vals, ctx) do
    case resolve_type({:var, dname}, %{}, MapSet.new(), MapSet.new(), ctx) do
      {:ok, {:record, ^dname, _, _, _, _} = r} ->
        r

      {:error, reason} ->
        case Map.get(ctx.datas, dname) do
          %{ctors: [%{name: ^cname} = ctor]} = d ->
            if Map.get(d, :indices, []) != [] do
              scope!("type #{dname} is indexed (only statically sized vectors are supported)")
            end

            if data_mentions_self?(d) do
              scope!("type #{dname} is recursive (requires heap allocation)")
            end

            {pis, _} = split_telescope(ctor.type)

            {live_fields, mask} =
              pis
              |> Enum.reduce({[], [], live_vals}, fn {q, _dom, fname}, {lacc, macc, vals} ->
                if erased_qty?(q) do
                  {lacc, [:erased | macc], vals}
                else
                  [v | rest] = vals

                  fty =
                    infer_val_type(v, ctx) ||
                      scope!("field #{fname} of #{dname} has no combinational Verilog layout")

                  {[{fname, fty} | lacc], [{:live, fname, fty} | macc], rest}
                end
              end)
              |> then(fn {lacc, macc, _} -> {Enum.reverse(lacc), Enum.reverse(macc)} end)

            total_w = Enum.reduce(live_fields, 0, fn {_fn, fty}, acc -> acc + bit_width(fty) end)
            {:record, dname, cname, live_fields, mask, total_w}

          _ ->
            scope!("type #{dname} #{reason}")
        end

      {:ok, _other} ->
        scope!("type #{dname} has no combinational Verilog layout")
    end
  end

  defp infer_val_type({:hw, ty, _}, _ctx), do: ty
  defp infer_val_type({:lit_word, k, _}, _ctx), do: k
  defp infer_val_type({:lit_bool, _}, _ctx), do: :wbool
  defp infer_val_type({:opt_val, :none, inner}, _ctx), do: {:opt, inner}

  defp infer_val_type({:opt_val, :some, v}, ctx) do
    case infer_val_type(v, ctx) do
      nil -> nil
      t -> {:opt, t}
    end
  end

  defp infer_val_type({:pair_val, a, b}, ctx) do
    case {infer_val_type(a, ctx), infer_val_type(b, ctx)} do
      {ta, tb} when ta != nil and tb != nil -> {:pair, ta, tb}
      _ -> nil
    end
  end

  defp infer_val_type({:vec_val, dname, ety, elems}, ctx) do
    elem_ty =
      ety ||
        case elems do
          [h | _] -> infer_val_type(h, ctx)
          [] -> nil
        end

    if elem_ty, do: {:vec, dname, elem_ty, length(elems)}, else: nil
  end

  defp infer_val_type({:con_val, dname, _cname, _vals}, ctx) do
    case resolve_type({:var, dname}, %{}, MapSet.new(), MapSet.new(), ctx) do
      {:ok, ty} -> ty
      {:error, _} -> nil
    end
  end

  defp infer_val_type(_, _ctx), do: nil

  defp resolve_motive(mot, env, expected, ctx) do
    {body, env1} = peel_motive_lams(mot, env)

    case resolve_type(body, env1, MapSet.new(), MapSet.new(), ctx) do
      {:ok, ty} -> ty
      {:error, _} -> expected
    end
  end

  defp peel_motive_lams({:lam, _q, _dom, x, body}, env),
    do: peel_motive_lams(body, Map.delete(env, x))

  defp peel_motive_lams({:ann, t, _}, env), do: peel_motive_lams(t, env)
  defp peel_motive_lams(t, env), do: {t, env}

  # ---------------------------------------------------------------------
  # Wire allocation and Verilog-2001 formatting helpers
  # ---------------------------------------------------------------------

  defp ensure_wire(expr, ty, st) do
    if simple_wire_name?(expr) do
      {expr, st}
    else
      bind_wire(expr, ty, st)
    end
  end

  defp simple_wire_name?(expr) when is_binary(expr) do
    Regex.match?(~r/^[A-Za-z_][A-Za-z0-9_]*$/, expr)
  end

  defp bind_wire(rhs, ty, st) do
    bind_raw_wire(rhs, bit_width(ty), st)
  end

  defp bind_raw_wire(rhs, width, st) do
    wname = "muro__w#{st.next_wire}"
    decl = wire_decl(wname, width, false)
    stmt = "  assign #{wname} = #{rhs};"

    {wname,
     %{st | next_wire: st.next_wire + 1, decls: [decl | st.decls], stmts: [stmt | st.stmts]}}
  end

  defp bind_signed_wire(rhs, width, st) do
    wname = "muro__s#{st.next_wire}"
    decl = wire_decl(wname, width, true)
    stmt = "  assign #{wname} = #{rhs};"

    {wname,
     %{st | next_wire: st.next_wire + 1, decls: [decl | st.decls], stmts: [stmt | st.stmts]}}
  end

  defp alloc_wire(ty, st) do
    wname = "muro__w#{st.next_wire}"
    decl = wire_decl(wname, bit_width(ty), false)
    {wname, %{st | next_wire: st.next_wire + 1, decls: [decl | st.decls]}}
  end

  defp alloc_inst(st) do
    iname = "muro__u#{st.next_inst}"
    {iname, %{st | next_inst: st.next_inst + 1}}
  end

  defp wire_decl(name, 1, false), do: "  wire #{name};"
  defp wire_decl(name, w, false), do: "  wire [#{w - 1}:0] #{name};"
  defp wire_decl(name, w, true), do: "  wire signed [#{w - 1}:0] #{name};"

  # Never index a 1-bit scalar wire; return the wire directly when selecting all bits.
  defp slice_wire(wire, total_w, hi, lo) when hi == total_w - 1 and lo == 0, do: wire
  defp slice_wire(wire, _total_w, hi, hi), do: "#{wire}[#{hi}]"
  defp slice_wire(wire, _total_w, hi, lo), do: "#{wire}[#{hi}:#{lo}]"

  defp verilog_lit(1, 0), do: "1'b0"
  defp verilog_lit(1, 1), do: "1'b1"

  defp verilog_lit(w, n) when w > 1 do
    digits = div(w + 3, 4)
    hex = n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(digits, "0")
    "#{w}'h#{hex}"
  end

  # ---------------------------------------------------------------------
  # Topological ordering and cycle detection across exported modules
  # ---------------------------------------------------------------------

  defp topo_order(targets, results) do
    order = Enum.map(targets, & &1.name)
    pos = order |> Enum.with_index() |> Map.new()

    deps_map =
      Map.new(order, fn name ->
        {name, results |> Map.fetch!(name) |> Map.fetch!(:deps)}
      end)

    case kahn(order, deps_map, pos, []) do
      {:ok, sorted} ->
        {:ok, sorted}

      {:cycle, remaining} ->
        faults =
          Enum.map(remaining, fn name ->
            {name, "unbounded or data-dependent recursion in #{name}"}
          end)

        {:error, faults}
    end
  end

  defp kahn([], _deps, _pos, acc), do: {:ok, Enum.reverse(acc)}

  defp kahn(remaining, deps_map, pos, acc) do
    ready =
      remaining
      |> Enum.filter(fn name ->
        Map.fetch!(deps_map, name) |> Enum.all?(fn d -> d not in remaining end)
      end)
      |> Enum.sort_by(&Map.fetch!(pos, &1))

    case ready do
      [] ->
        {:cycle, Enum.sort_by(remaining, &Map.fetch!(pos, &1))}

      [next | _] ->
        kahn(List.delete(remaining, next), deps_map, pos, [next | acc])
    end
  end

  # ---------------------------------------------------------------------
  # File rendering
  # ---------------------------------------------------------------------

  defp format_file(stem, ordered_names, results) do
    header = """
    // Generated by muro from #{stem}.muro. Do not edit.
    #{@trust}

    `default_nettype none
    """

    modules = Enum.map_join(ordered_names, "\n\n", &format_module(Map.fetch!(results, &1)))

    header <> "\n" <> modules <> "\n\n`default_nettype wire\n"
  end

  defp format_module(mod) do
    sig_comment = format_sig_comment(mod)

    port_lines =
      Enum.map(mod.params, fn {_sx, pname, ty} ->
        "  input  wire #{port_range(bit_width(ty))}#{pname}"
      end) ++ ["  output wire #{port_range(bit_width(mod.ret))}muro_out"]

    ports = Enum.join(port_lines, ",\n")

    body_parts =
      [
        Enum.join(mod.decls, "\n"),
        Enum.join(mod.stmts, "\n"),
        "  assign muro_out = #{mod.out_expr};"
      ]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")

    """
    #{sig_comment}
    module #{mod.mod_name} (
    #{ports}
    );
    #{body_parts}
    endmodule\
    """
  end

  defp port_range(1), do: ""
  defp port_range(w), do: "[#{w - 1}:0] "

  defp format_sig_comment(mod) do
    params =
      Enum.map_join(mod.params, ", ", fn {_sx, pname, ty} ->
        "#{pname} : #{format_type(ty)}"
      end)

    "// run #{mod.name}(#{params}) -> #{format_type(mod.ret)}"
  end

  defp format_type(:wbool), do: "WBool [0:0]"
  defp format_type(:u8), do: "U8 [7:0]"
  defp format_type(:u32), do: "U32 [31:0]"
  defp format_type(:u64), do: "U64 [63:0]"
  defp format_type(:i64), do: "I64 [63:0]"
  defp format_type({:enum, name, _ctors, w}), do: "#{name} [#{w - 1}:0]"
  defp format_type({:opt, inner}), do: "Opt(#{format_type(inner)}) [#{bit_width(inner)}:0]"

  defp format_type({:pair, a, b}),
    do: "(#{format_type(a)} * #{format_type(b)}) [#{bit_width(a) + bit_width(b) - 1}:0]"

  defp format_type({:record, name, _c, _fs, _m, w}), do: "#{name} [#{w - 1}:0]"
  defp format_type({:vec, name, elem, 0}), do: "#{name}(#{format_type(elem)}, 0) [0:0]"

  defp format_type({:vec, name, elem, len}),
    do: "#{name}(#{format_type(elem)}, #{len}) [#{len * bit_width(elem) - 1}:0]"

  # ---------------------------------------------------------------------
  # Utilities
  # ---------------------------------------------------------------------

  defp spell_ident(name) when is_binary(name) do
    folded = String.replace(name, "-", "_")

    cond do
      Regex.match?(~r/^[A-Za-z][A-Za-z0-9_]*$/, folded) and
        not String.contains?(folded, "__") and
          not MapSet.member?(@reserved, folded) ->
        folded

      true ->
        Name.spell(name, @reserved)
    end
  end

  defp strip_ann({:ann, t, _}), do: strip_ann(t)
  defp strip_ann({:rwt, _, _, _, t}), do: strip_ann(t)
  defp strip_ann({:rwt, _, _, t}), do: strip_ann(t)
  defp strip_ann(t), do: t

  defp split_telescope(ty), do: split_telescope(ty, [])

  defp split_telescope(ty, acc) do
    case strip_ann(ty) do
      {:pi, q, a, x, b} -> split_telescope(b, [{q, a, x} | acc])
      ret -> {Enum.reverse(acc), ret}
    end
  end

  defp app_spine(t), do: app_spine(t, [])
  defp app_spine({:app, f, a}, acc), do: app_spine(f, [a | acc])
  defp app_spine({:ann, t, _}, acc), do: app_spine(t, acc)
  defp app_spine(head, acc), do: {head, acc}

  defp head_name({:var, name}) when is_binary(name), do: name
  defp head_name({:def, name}) when is_binary(name), do: name
  defp head_name(_), do: nil

  defp erased_qty?(q), do: Grade.kernel_qty(q) == :erased

  defp enum_data?(%{ctors: ctors} = d) when is_list(ctors) and ctors != [] do
    Map.get(d, :indices, []) == [] and
      Enum.all?(ctors, fn ctor ->
        {pis, _ret} = split_telescope(ctor.type)
        Enum.all?(pis, fn {q, _dom, _x} -> erased_qty?(q) end)
      end)
  end

  defp enum_data?(_), do: false

  defp type_type?(ast), do: strip_ann(ast) == :typ

  defp scope!(reason), do: throw({:vscope, reason})
end
