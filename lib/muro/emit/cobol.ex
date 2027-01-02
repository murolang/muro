defmodule Muro.Emit.Cobol do
  @moduledoc """
  GnuCOBOL image of a book.

  One free-format file. Truly recursive runs are `IS RECURSIVE` subprograms
  with `LOCAL-STORAGE`; non-recursive, self-tail-recursive, and mutually
  tail-recursive runs use `WORKING-STORAGE` with zero-copy `(pointer, offset,
  length)` slice views, a static literal and typed-constant pool, a bump arena
  for byte/string concatenation, IR inlining for small and single-caller
  helpers, and internal `PERFORM` paragraphs inside shared host programs.

  External ABIs of exported `PROGRAM-ID` subprograms use native binary fields
  for `Nat`, `U8`, `U32`, `U64`, `I64`, and `WBool`, and a length plus fixed
  `PIC X` buffer of #{4096} octets for `Slice`, `Bytes`, and `String`. A closed
  literal longer than that is refused at emit time. A concatenation past that
  stops the process with status 1. Spec and evidence are omitted. A session, a
  choreography, a keyed family, a temporal formula, a stream, a lambda, a fold,
  an F32 operator, polymorphic data, indexed data, or recursive data is refused.

  `Nat` in this image is a checked 64-bit word. A closed numeral above
  2^64-1 is refused, and `suc` traps at 2^64-1.
  """

  alias Muro.Emit.CobolWords

  @cap 4096
  @u64 18_446_744_073_709_551_616
  @u64max 18_446_744_073_709_551_615
  @half 9_223_372_036_854_775_808
  @i64max 9_223_372_036_854_775_807
  @u32max 4_294_967_295
  @i32max 2_147_483_647
  @reserved_ids ["MURO-BITOP", "MURO-TRAP", "MURO-NAT-TRAP"]

  @inline_small_limit 45
  @inline_single_limit 240
  @inline_caller_cap 900
  @inline_tiny_limit 25
  @inline_multi_budget 180
  @inline_rounds 4
  # A longer literal keeps the scanned loop. Header names sit under this.
  @eq_ci_unroll 48
  @group_move_limit 512
  @by_ptr_limit 32
  @max_arena_cap 16_777_216
  @gc_slack 16_384

  @doc false
  def slice_cap, do: @cap

  @doc false
  def mangle(name) when is_binary(name), do: hd(mangle_all([name]))

  @doc false
  def mangle_all(names) when is_list(names), do: assign(names, MapSet.new())

  @doc """
  Free-format GnuCOBOL for the runs in `book`.

  `path` is the book path. It selects the entry-file runs. Other runs
  are emitted only when an entry-file run reaches them.
  """
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) and is_list(opts) do
    case Muro.Emit.BufRefuse.prepare(book, :cobol) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        render_f32(book, path, opts)
    end
  end

  defp render_f32(book, path, _opts) do
    case Muro.Emit.F32Refuse.prepare(book, :cobol) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_book(book, path) do
          {:ok, src} -> {:ok, source_header() <> Muro.Emit.F32Refuse.banner(:cobol, notes) <> src}
          other -> other
        end
    end
  end

  defp source_header do
    """
    >>SOURCE FORMAT FREE
    *> GnuCOBOL image. Nat and machine words are native binary. Slice capacity is #{@cap}.
    """
  end

  defp render_book(book, path) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    with :ok <- Muro.Fail.refuse_emit(book),
         :ok <- refuse_kinds(book) do
      book = keep_reachable(book, path)
      runs = Enum.filter(book, &(Map.get(&1, :mode) == :run))

      if runs == [] do
        {:error, "#{Path.basename(path)} has no run to emit"}
      else
        compile(book, runs)
      end
    end
  end

  defp refuse_kinds(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in [:session, :choreography, :family, :temporal])) do
      nil -> :ok
      %{kind: kind, name: name} -> {:error, "cobol: #{kind_word(kind)} in #{name}"}
    end
  end

  defp kind_word(:session), do: "session"
  defp kind_word(:choreography), do: "choreography"
  defp kind_word(:family), do: "keyed family"
  defp kind_word(:temporal), do: "temporal formula"

  defp keep_reachable(book, path) do
    roots =
      for d <- book,
          Map.get(d, :mode) == :run,
          same_file?(Map.get(d, :file), path),
          do: d.name

    keep = close_mentions(book, MapSet.new(roots))

    Enum.filter(book, fn d ->
      Map.get(d, :mode) != :run or MapSet.member?(keep, d.name)
    end)
  end

  defp same_file?(file, path) when is_binary(file) and is_binary(path) do
    Path.expand(file) == Path.expand(path)
  end

  defp same_file?(_, _), do: false

  defp close_mentions(book, keep) do
    runs = Enum.filter(book, &(Map.get(&1, :mode) == :run and MapSet.member?(keep, &1.name)))

    more =
      Enum.reduce(runs, keep, fn d, acc ->
        MapSet.union(acc, mentions(Map.get(d, :body), mentions(Map.get(d, :type), MapSet.new())))
      end)

    if MapSet.equal?(more, keep), do: keep, else: close_mentions(book, more)
  end

  defp mentions({:def, name}, acc) when is_binary(name), do: MapSet.put(acc, name)
  defp mentions({:var, name}, acc) when is_binary(name), do: MapSet.put(acc, name)

  defp mentions(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &mentions/2)
  end

  defp mentions(t, acc) when is_list(t), do: Enum.reduce(t, acc, &mentions/2)
  defp mentions(_, acc), do: acc

  # -- compilation pipeline ------------------------------------------------

  defp compile(book, _runs) do
    case Muro.IR.elaborate(book, refuse_f32: true) do
      {:error, reason} ->
        {:error, reason}

      {:ok, funs} ->
        book = Muro.Emit.QuotientRaw.prune(book, funs: funs)

        try do
          schema = schema_of(book)
          Enum.each(funs, &validate_fun!(&1, schema))

          ids = assign(Enum.map(funs, & &1.name), MapSet.new(@reserved_ids))
          id_of = Map.new(Enum.zip(Enum.map(funs, & &1.name), ids))

          funs =
            Enum.map(funs, fn fun ->
              Map.put(fun, :id, Map.fetch!(id_of, fun.name))
            end)

          funs = optimize_ir(funs, schema)
          pre_classes = classify_funs(funs)
          funs = split_shared_internals(funs, pre_classes)
          funs = unique_clone_ids(funs, MapSet.new(ids))
          funs = drop_dead_internals(funs)
          known = Map.new(funs, &{&1.name, &1})
          classes = classify_funs(funs)

          # Fresh ids claimed for clones are taken too, so later ENTRY names
          # cannot collide with a clone's PROGRAM-ID.
          used_ids =
            Enum.reduce(funs, MapSet.union(MapSet.new(@reserved_ids), MapSet.new(ids)), fn f,
                                                                                           acc ->
              MapSet.put(acc, Map.fetch!(f, :id))
            end)

          {texts, need_bit} = emit_all(funs, known, classes, schema, used_ids)

          body = Enum.join(texts, "\n")
          extra = if need_bit, do: "\n" <> bitop_program(), else: ""
          {:ok, body <> extra}
        catch
          {:cobol, msg} -> {:error, msg}
        end
    end
  end

  defp validate_fun!(fun, schema) do
    if Map.get(fun, :fold) == true or term_has?(fun.body, :bfold) do
      boom("cobol: fold in #{fun.name}")
    end

    refuse_term(fun.body, fun.name)
    validate_literals!(fun.body)
    Enum.each(fun.params, fn p -> demand_lay(Muro.IR.param_lay(p), schema, fun.name) end)
    demand_lay(fun.ret, schema, fun.name)
    :ok
  end

  defp validate_literals!({:nat, n}) when is_integer(n) and n >= @u64 do
    boom("cobol: nat literal")
  end

  defp validate_literals!({:byt, bin}) when is_binary(bin) and byte_size(bin) > @cap do
    boom("cobol: slice literal exceeds #{@cap}")
  end

  defp validate_literals!({:str, bin}) when is_binary(bin) and byte_size(bin) > @cap do
    boom("cobol: slice literal exceeds #{@cap}")
  end

  defp validate_literals!(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.each(&validate_literals!/1)
  end

  defp validate_literals!(t) when is_list(t), do: Enum.each(t, &validate_literals!/1)
  defp validate_literals!(_), do: :ok

  # -- call graph and SCC classification -----------------------------------

  defp classify_funs(funs) do
    names = MapSet.new(funs, & &1.name)
    known = Map.new(funs, &{&1.name, &1})

    call_info =
      Map.new(funs, fn fun ->
        {tail_s, nontail_s} = scan_calls(fun.body, true, names, MapSet.new(), MapSet.new())
        {fun.name, {tail_s, nontail_s}}
      end)

    adj =
      Map.new(call_info, fn {u, {t, nt}} ->
        {u, MapSet.union(t, nt) |> MapSet.to_list()}
      end)

    sccs = tarjan_sccs(Enum.map(funs, & &1.name), adj)

    {classes, _} =
      Enum.reduce(sccs, {%{}, 1}, fn comp, {acc, scc_id} ->
        comp_set = MapSet.new(comp)

        has_nontail =
          Enum.any?(comp, fn u ->
            {_t, nt} = Map.fetch!(call_info, u)
            not MapSet.disjoint?(nt, comp_set)
          end)

        cond do
          has_nontail ->
            {Enum.reduce(comp, acc, &Map.put(&2, &1, :recursive)), scc_id}

          length(comp) > 1 ->
            rets = comp |> Enum.map(&Map.fetch!(known, &1).ret) |> Enum.uniq()

            if length(rets) == 1 do
              ordered = Enum.filter(Enum.map(funs, & &1.name), &MapSet.member?(comp_set, &1))
              tag = {:mutual_tco, scc_id, ordered}
              {Enum.reduce(ordered, acc, &Map.put(&2, &1, tag)), scc_id + 1}
            else
              {Enum.reduce(comp, acc, &Map.put(&2, &1, :recursive)), scc_id}
            end

          true ->
            [u] = comp
            {t, _nt} = Map.fetch!(call_info, u)
            cls = if MapSet.member?(t, u), do: :tco, else: :plain
            {Map.put(acc, u, cls), scc_id}
        end
      end)

    classes
  end

  defp scan_calls({:let, _n, :erased, _g, _v, body}, tail?, names, tacc, ntacc) do
    scan_calls(body, tail?, names, tacc, ntacc)
  end

  defp scan_calls({:let, _n, _lay, _g, val, body}, tail?, names, tacc, ntacc) do
    {tacc, ntacc} = scan_calls(val, false, names, tacc, ntacc)
    scan_calls(body, tail?, names, tacc, ntacc)
  end

  defp scan_calls({:letp, _a, _b, scrut, body}, tail?, names, tacc, ntacc) do
    {tacc, ntacc} = scan_calls(scrut, false, names, tacc, ntacc)
    scan_calls(body, tail?, names, tacc, ntacc)
  end

  defp scan_calls({:match, {:wrd, _k, :none, []}, arms}, tail?, names, tacc, ntacc) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == "wnone" end) do
      {:arm, _, _, body} -> scan_calls(body, tail?, names, tacc, ntacc)
      nil -> {tacc, ntacc}
    end
  end

  defp scan_calls({:match, scrut, arms}, tail?, names, tacc, ntacc) do
    {tacc, ntacc} = scan_calls(scrut, false, names, tacc, ntacc)

    Enum.reduce(arms, {tacc, ntacc}, fn {:arm, _ctor, _binders, body}, {ta, nta} ->
      scan_calls(body, tail?, names, ta, nta)
    end)
  end

  defp scan_calls({:call, name, args}, tail?, names, tacc, ntacc) when is_binary(name) do
    {tacc, ntacc} = scan_calls(args, false, names, tacc, ntacc)

    if MapSet.member?(names, name) do
      if tail?, do: {MapSet.put(tacc, name), ntacc}, else: {tacc, MapSet.put(ntacc, name)}
    else
      {tacc, ntacc}
    end
  end

  defp scan_calls(t, _tail?, names, tacc, ntacc) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce({tacc, ntacc}, fn el, {ta, nta} ->
      scan_calls(el, false, names, ta, nta)
    end)
  end

  defp scan_calls(t, _tail?, names, tacc, ntacc) when is_list(t) do
    Enum.reduce(t, {tacc, ntacc}, fn el, {ta, nta} ->
      scan_calls(el, false, names, ta, nta)
    end)
  end

  defp scan_calls(_, _tail?, _names, tacc, ntacc), do: {tacc, ntacc}

  defp tarjan_sccs(nodes, adj) do
    st = %{index: 0, indices: %{}, lowlink: %{}, stack: [], on_stack: MapSet.new(), sccs: []}

    st =
      Enum.reduce(nodes, st, fn v, st ->
        if Map.has_key?(st.indices, v), do: st, else: strongconnect(v, adj, st)
      end)

    Enum.reverse(st.sccs)
  end

  defp strongconnect(v, adj, st) do
    idx = st.index

    st = %{
      st
      | index: idx + 1,
        indices: Map.put(st.indices, v, idx),
        lowlink: Map.put(st.lowlink, v, idx),
        stack: [v | st.stack],
        on_stack: MapSet.put(st.on_stack, v)
    }

    st =
      Enum.reduce(Map.get(adj, v, []), st, fn w, st ->
        cond do
          not Map.has_key?(st.indices, w) ->
            st = strongconnect(w, adj, st)
            lv = min(Map.fetch!(st.lowlink, v), Map.fetch!(st.lowlink, w))
            %{st | lowlink: Map.put(st.lowlink, v, lv)}

          MapSet.member?(st.on_stack, w) ->
            lv = min(Map.fetch!(st.lowlink, v), Map.fetch!(st.indices, w))
            %{st | lowlink: Map.put(st.lowlink, v, lv)}

          true ->
            st
        end
      end)

    if Map.fetch!(st.lowlink, v) == Map.fetch!(st.indices, v) do
      {comp, stack, on_stack} = pop_scc(st.stack, st.on_stack, v, [])
      %{st | stack: stack, on_stack: on_stack, sccs: [comp | st.sccs]}
    else
      st
    end
  end

  defp pop_scc([w | rest], on_stack, v, acc) do
    on_stack = MapSet.delete(on_stack, w)
    acc = [w | acc]
    if w == v, do: {acc, rest, on_stack}, else: pop_scc(rest, on_stack, v, acc)
  end

  # -- IR inlining and algebraic simplification ----------------------------

  defp optimize_ir(funs, schema) do
    {funs, counter} = alpha_rename_funs(funs, 0)
    {funs, counter} = simplify_funs(funs, schema, counter)
    funs = mark_ws_trims(funs)
    funs = rewrite_eq_ci(funs)
    {funs, counter} = inline_rounds(funs, schema, @inline_rounds, counter)
    {funs, counter} = inline_mutual_single_peers(funs, schema, counter)
    lift_tco_tail_args(funs, counter)
  end

  defp alpha_rename_funs(funs, ctr) do
    {rev, ctr} =
      Enum.reduce(funs, {[], ctr}, fn f, {acc, c} ->
        {f2, c} = alpha_rename_fun(f, c)
        {[f2 | acc], c}
      end)

    {Enum.reverse(rev), ctr}
  end

  defp alpha_rename_fun(fun, ctr) do
    {rev_params, sub, ctr} =
      Enum.reduce(fun.params, {[], %{}, ctr}, fn param, {acc, s, c} ->
        old = Muro.IR.param_name(param)
        fresh = "#v#{c}"
        {[rename_param(param, fresh) | acc], Map.put(s, old, {:var, fresh}), c + 1}
      end)

    {body2, ctr} = alpha_subst(fun.body, sub, ctr)
    {%{fun | params: Enum.reverse(rev_params), body: body2}, ctr}
  end

  defp rename_param({_n, lay}, fresh), do: {fresh, lay}
  defp rename_param({_n, lay, g}, fresh), do: {fresh, lay, g}

  defp simplify_funs(funs, schema, ctr) do
    {rev, ctr} =
      Enum.reduce(funs, {[], ctr}, fn f, {acc, c} ->
        {body2, c} = simplify_ir(f.body, schema, c)
        {[%{f | body: body2} | acc], c}
      end)

    {Enum.reverse(rev), ctr}
  end

  # A trim that drops leading and trailing space, tab, and CR (not LF) is one
  # two-pointer walk. The helpers stay available for any other caller.
  defp mark_ws_trims(funs) do
    is_ws = MapSet.new(for f <- funs, is_ws_fun?(f), do: f.name)
    left = MapSet.new(for f <- funs, trim_side_fun?(f, is_ws, :left), do: f.name)
    right = MapSet.new(for f <- funs, trim_side_fun?(f, is_ws, :right), do: f.name)

    Enum.map(funs, fn f ->
      if composed_ws_trim?(f, left, right), do: Map.put(f, :ws_trim, true), else: f
    end)
  end

  defp is_ws_fun?(%{params: [p], ret: :wbool, body: body}) do
    Muro.IR.param_lay(p) == :u8 and is_ws_body?(body, Muro.IR.param_name(p))
  end

  defp is_ws_fun?(_), do: false

  defp is_ws_body?({:match, scrut, arms}, b) do
    u8_eq_lit?(scrut, b, 32) and arm_is?(arms, "wtrue", {:wrd, :u8, true, []}) and
      case arm_body(arms, "wfalse") do
        {:match, scrut2, arms2} ->
          u8_eq_lit?(scrut2, b, 9) and arm_is?(arms2, "wtrue", {:wrd, :u8, true, []}) and
            u8_eq_lit?(arm_body(arms2, "wfalse"), b, 13)

        _ ->
          false
      end
  end

  defp is_ws_body?(_, _), do: false

  defp trim_side_fun?(%{name: name, params: [f, s], ret: :slice, body: body}, is_ws, which) do
    Muro.IR.param_lay(f) == :nat and Muro.IR.param_lay(s) == :slice and
      trim_side_body?(
        body,
        name,
        is_ws,
        Muro.IR.param_name(f),
        Muro.IR.param_name(s),
        which
      )
  end

  defp trim_side_fun?(_, _, _), do: false

  defp trim_side_body?({:match, {:var, fuel}, arms}, self, is_ws, fuel, s, which) do
    arm_is?(arms, "zero", {:var, s}) and
      case arm_binders(arms, "suc") do
        {[f1], inner} -> trim_side_suc?(inner, self, is_ws, f1, s, which)
        _ -> false
      end
  end

  defp trim_side_body?(_, _, _, _, _, _), do: false

  defp trim_side_suc?(
         {:match, {:bget, {:var, s}, {:wrd, :u64, {:lit, :u64, 0}, []}}, arms},
         self,
         is_ws,
         f1,
         s,
         :left
       ) do
    arm_is?(arms, "wnone", {:var, s}) and
      case arm_binders(arms, "wsome") do
        {[c], {:match, {:call, ws, [{:var, c}]}, warms}} ->
          MapSet.member?(is_ws, ws) and arm_is?(warms, "wfalse", {:var, s}) and
            arm_is?(warms, "wtrue", {:call, self, [{:var, f1}, drop_first(s)]})

        _ ->
          false
      end
  end

  defp trim_side_suc?({:match, scrut, arms}, self, is_ws, f1, s, :right) do
    u64_eq_len0?(scrut, s) and arm_is?(arms, "wtrue", {:var, s}) and
      case arm_body(arms, "wfalse") do
        {:match, {:bget, {:var, ^s}, idx}, garms} ->
          idx == len_minus1(s) and arm_is?(garms, "wnone", {:var, s}) and
            case arm_binders(garms, "wsome") do
              {[c], {:match, {:call, ws, [{:var, c}]}, warms}} ->
                MapSet.member?(is_ws, ws) and arm_is?(warms, "wfalse", {:var, s}) and
                  arm_is?(warms, "wtrue", {:call, self, [{:var, f1}, drop_last(s)]})

              _ ->
                false
            end

        _ ->
          false
      end
  end

  defp trim_side_suc?(_, _, _, _, _, _), do: false

  defp composed_ws_trim?(%{params: [p], ret: :slice, body: body}, left, right) do
    s = Muro.IR.param_name(p)
    Muro.IR.param_lay(p) == :slice and composed_ws_body?(body, s, left, right)
  end

  defp composed_ws_trim?(_, _, _), do: false

  defp composed_ws_body?(
         {:call, right, [fuel, {:call, left, [fuel2, {:var, s}]}]},
         s,
         lefts,
         rights
       ) do
    fuel == ton_len(s) and fuel2 == ton_len(s) and MapSet.member?(lefts, left) and
      MapSet.member?(rights, right)
  end

  defp composed_ws_body?(_, _, _, _), do: false

  defp ton_len(s), do: {:wrd, :u64, :ton, [{:blen, {:var, s}}]}

  defp len_minus1(s),
    do: {:wrd, :u64, :sub, [{:blen, {:var, s}}, {:wrd, :u64, {:lit, :u64, 1}, []}]}

  defp drop_first(s), do: {:bsub, {:var, s}, {:wrd, :u64, {:lit, :u64, 1}, []}, len_minus1(s)}
  defp drop_last(s), do: {:bsub, {:var, s}, {:wrd, :u64, {:lit, :u64, 0}, []}, len_minus1(s)}

  defp u8_eq_lit?({:wrd, :u8, :eq, [a, b]}, var, n) do
    lit = {:wrd, :u8, {:lit, :u8, n}, []}
    (a == {:var, var} and b == lit) or (b == {:var, var} and a == lit)
  end

  defp u8_eq_lit?(_, _, _), do: false

  defp u64_eq_len0?({:wrd, :u64, :eq, [a, b]}, s) do
    lit = {:wrd, :u64, {:lit, :u64, 0}, []}
    bl = {:blen, {:var, s}}
    (a == bl and b == lit) or (b == bl and a == lit)
  end

  defp u64_eq_len0?(_, _), do: false

  # eq-ci against a byte literal is a length test and one compare per byte.
  # A-Z in the slice folds by adding 32. Any other byte matches exactly.
  # The literal is folded at compile time. This is the whole eq-ci call,
  # including its length test, so a longer literal is not a prefix match.
  defp rewrite_eq_ci(funs) do
    lowers = MapSet.new(for f <- funs, lower_ascii_fun?(f), do: f.name)
    froms = MapSet.new(for f <- funs, eq_ci_from_fun?(f, lowers), do: f.name)
    names = MapSet.new(for f <- funs, eq_ci_fun?(f, froms), do: f.name)

    if MapSet.size(names) == 0 do
      funs
    else
      Enum.map(funs, fn f -> %{f | body: rewrite_eq_ci_tm(f.body, names)} end)
    end
  end

  defp lower_ascii_fun?(%{params: [p], ret: :u8, body: body}) do
    b = Muro.IR.param_name(p)
    Muro.IR.param_lay(p) == :u8 and lower_ascii_body?(body, b)
  end

  defp lower_ascii_fun?(_), do: false

  defp lower_ascii_body?({:match, scrut, arms}, b) do
    scrut == {:wrd, :u8, :le, [u8_lit(65), {:var, b}]} and
      arm_is?(arms, "wfalse", {:var, b}) and
      case arm_body(arms, "wtrue") do
        {:match, scrut2, arms2} ->
          scrut2 == {:wrd, :u8, :le, [{:var, b}, u8_lit(90)]} and
            arm_is?(arms2, "wtrue", {:wrd, :u8, :add, [{:var, b}, u8_lit(32)]}) and
            arm_is?(arms2, "wfalse", {:var, b})

        _ ->
          false
      end
  end

  defp lower_ascii_body?(_, _), do: false

  defp u8_lit(n), do: {:wrd, :u8, {:lit, :u8, n}, []}
  defp u64_lit(n), do: {:wrd, :u64, {:lit, :u64, n}, []}

  defp eq_ci_from_fun?(%{name: name, params: [fuel, a, b, i], ret: :wbool, body: body}, lowers) do
    Muro.IR.param_lay(fuel) == :nat and Muro.IR.param_lay(a) == :slice and
      Muro.IR.param_lay(b) == :slice and Muro.IR.param_lay(i) == :u64 and
      eq_ci_from_body?(
        body,
        name,
        lowers,
        Muro.IR.param_name(fuel),
        Muro.IR.param_name(a),
        Muro.IR.param_name(b),
        Muro.IR.param_name(i)
      )
  end

  defp eq_ci_from_fun?(_, _), do: false

  defp eq_ci_from_body?({:match, {:var, fuel}, arms}, self, lowers, fuel, a, b, i) do
    arm_is?(arms, "zero", {:wrd, :u8, true, []}) and
      case arm_binders(arms, "suc") do
        {[f1], inner} -> eq_ci_from_step?(inner, self, lowers, f1, a, b, i)
        _ -> false
      end
  end

  defp eq_ci_from_body?(_, _, _, _, _, _, _), do: false

  defp eq_ci_from_step?(
         {:match, {:bget, {:var, a}, {:var, i}}, arms},
         self,
         lowers,
         f1,
         a,
         b,
         i
       ) do
    arm_is?(arms, "wnone", {:wrd, :u8, false, []}) and
      case arm_binders(arms, "wsome") do
        {[ca], {:match, {:bget, {:var, ^b}, {:var, ^i}}, barms}} ->
          arm_is?(barms, "wnone", {:wrd, :u8, false, []}) and
            case arm_binders(barms, "wsome") do
              {[cb], {:match, scrut, carms}} ->
                eq_ci_lower_pair?(scrut, ca, cb, lowers) and
                  arm_is?(carms, "wfalse", {:wrd, :u8, false, []}) and
                  eq_ci_from_recur?(arm_body(carms, "wtrue"), self, f1, a, b, i)

              _ ->
                false
            end

        _ ->
          false
      end
  end

  defp eq_ci_from_step?(_, _, _, _, _, _, _), do: false

  defp eq_ci_lower_pair?({:wrd, :u8, :eq, [x, y]}, ca, cb, lowers) do
    (lower_call?(x, ca, lowers) and lower_call?(y, cb, lowers)) or
      (lower_call?(x, cb, lowers) and lower_call?(y, ca, lowers))
  end

  defp eq_ci_lower_pair?(_, _, _, _), do: false

  defp lower_call?({:call, name, [{:var, v}]}, v, lowers), do: MapSet.member?(lowers, name)
  defp lower_call?(_, _, _), do: false

  defp eq_ci_from_recur?(
         {:call, self, [{:var, f1}, {:var, a}, {:var, b}, inc]},
         self,
         f1,
         a,
         b,
         i
       ) do
    u64_inc?(inc, i)
  end

  defp eq_ci_from_recur?(_, _, _, _, _, _), do: false

  defp u64_inc?({:wrd, :u64, :add, [a, b]}, i) do
    one = u64_lit(1)
    v = {:var, i}
    (a == v and b == one) or (a == one and b == v)
  end

  defp u64_inc?(_, _), do: false

  defp eq_ci_fun?(%{params: [a, b], ret: :wbool, body: body}, froms) do
    an = Muro.IR.param_name(a)
    bn = Muro.IR.param_name(b)

    Muro.IR.param_lay(a) == :slice and Muro.IR.param_lay(b) == :slice and
      eq_ci_body?(body, an, bn, froms)
  end

  defp eq_ci_fun?(_, _), do: false

  defp eq_ci_body?({:match, scrut, arms}, a, b, froms) do
    len_eq_vars?(scrut, a, b) and arm_is?(arms, "wfalse", {:wrd, :u8, false, []}) and
      case arm_body(arms, "wtrue") do
        {:call, from, [fuel, {:var, ^a}, {:var, ^b}, zero]} ->
          MapSet.member?(froms, from) and fuel == ton_len(a) and zero == u64_lit(0)

        _ ->
          false
      end
  end

  defp eq_ci_body?(_, _, _, _), do: false

  defp len_eq_vars?({:wrd, :u64, :eq, [x, y]}, a, b) do
    la = {:blen, {:var, a}}
    lb = {:blen, {:var, b}}
    (x == la and y == lb) or (x == lb and y == la)
  end

  defp len_eq_vars?(_, _, _), do: false

  defp rewrite_eq_ci_tm({:call, name, args}, names) when is_binary(name) do
    args = Enum.map(args, &rewrite_eq_ci_tm(&1, names))
    hit? = MapSet.member?(names, name)

    case args do
      [{:byt, a}, {:byt, b}] when is_binary(a) and is_binary(b) and hit? ->
        if eq_ci_bins?(a, b), do: {:wrd, :u8, true, []}, else: {:wrd, :u8, false, []}

      [a, {:byt, bin}] when is_binary(bin) and hit? ->
        {:eqci, name, a, bin}

      [{:byt, bin}, b] when is_binary(bin) and hit? ->
        {:eqci, name, b, bin}

      _ ->
        {:call, name, args}
    end
  end

  defp rewrite_eq_ci_tm({:let, n, lay, g, val, body}, names) do
    {:let, n, lay, g, rewrite_eq_ci_tm(val, names), rewrite_eq_ci_tm(body, names)}
  end

  defp rewrite_eq_ci_tm({:letp, a, b, scrut, body}, names) do
    {:letp, a, b, rewrite_eq_ci_tm(scrut, names), rewrite_eq_ci_tm(body, names)}
  end

  defp rewrite_eq_ci_tm({:match, scrut, arms}, names) do
    arms =
      Enum.map(arms, fn {:arm, ctor, binders, body} ->
        {:arm, ctor, binders, rewrite_eq_ci_tm(body, names)}
      end)

    {:match, rewrite_eq_ci_tm(scrut, names), arms}
  end

  defp rewrite_eq_ci_tm(t, names) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rewrite_eq_ci_tm(&1, names)) |> List.to_tuple()
  end

  defp rewrite_eq_ci_tm(t, names) when is_list(t), do: Enum.map(t, &rewrite_eq_ci_tm(&1, names))
  defp rewrite_eq_ci_tm(t, _names), do: t

  defp eq_ci_bins?(a, b) do
    byte_size(a) == byte_size(b) and
      a
      |> :binary.bin_to_list()
      |> Enum.zip(:binary.bin_to_list(b))
      |> Enum.all?(fn {x, y} -> lower_ascii(x) == lower_ascii(y) end)
  end

  defp lower_ascii(b) when b >= 65 and b <= 90, do: b + 32
  defp lower_ascii(b), do: b

  defp arm_body(arms, name) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == name end) do
      {:arm, _, _, body} -> body
      nil -> nil
    end
  end

  defp arm_binders(arms, name) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == name end) do
      {:arm, _, binders, body} -> {binders, body}
      nil -> nil
    end
  end

  defp arm_is?(arms, name, body), do: arm_body(arms, name) == body

  defp inline_rounds(funs, _schema, 0, counter), do: {funs, counter}

  defp inline_rounds(funs, schema, rounds, counter) do
    classes = classify_funs(funs)
    counts = count_call_sites(funs)
    known = Map.new(funs, &{&1.name, &1})

    eligible =
      Map.new(funs, fn f ->
        sz = ir_size(f.body)
        plain? = Map.fetch!(classes, f.name) == :plain
        cnt = Map.get(counts, f.name, 0)
        # The whitespace trim stays one paragraph so a delimiter scan
        # recorded in its argument is still there when the caller continues.
        # The exported program is still emitted for the external ABI.
        ws_trim? = Map.get(f, :ws_trim, false)

        ok? =
          plain? and not ws_trim? and
            (sz <= @inline_tiny_limit or
               (sz <= @inline_small_limit and cnt * sz <= @inline_multi_budget) or
               (cnt == 1 and sz <= @inline_single_limit))

        {f.name, {ok?, sz}}
      end)

    {rev_funs, changed?, counter} =
      Enum.reduce(funs, {[], false, counter}, fn f, {acc, chg, ctr} ->
        if Map.get(f, :ws_trim, false) do
          {[f | acc], chg, ctr}
        else
          caller_sz = ir_size(f.body)
          {body2, f_chg, _csz, ctr} = inline_term(f.body, f.name, caller_sz, known, eligible, ctr)
          {body2, ctr} = if f_chg, do: simplify_ir(body2, schema, ctr), else: {body2, ctr}
          {[%{f | body: body2} | acc], chg or f_chg, ctr}
        end
      end)

    funs2 = Enum.reverse(rev_funs)
    if changed?, do: inline_rounds(funs2, schema, rounds - 1, counter), else: {funs2, counter}
  end

  # In a mutual-TCO SCC, if member `g` is only called by one peer `f` (which is
  # called from outside the SCC), inlining `g` into `f` collapses the mutual
  # cycle into a single self-TCO loop (e.g. scan-headers / scan-dispatch).
  defp inline_mutual_single_peers(funs, schema, counter) do
    classes = classify_funs(funs)
    counts = count_call_sites(funs)
    callers = call_sites_by_caller(funs)
    known = Map.new(funs, &{&1.name, &1})

    peer_inlines =
      classes
      |> Enum.reduce(%{}, fn
        {fname, {:mutual_tco, _id, members}}, acc ->
          member_set = MapSet.new(members)

          ext_called? =
            callers
            |> Map.get(fname, MapSet.new())
            |> Enum.any?(fn c -> not MapSet.member?(member_set, c) end)

          if ext_called? do
            peers =
              Enum.filter(members, fn g ->
                g != fname and Map.get(counts, g, 0) == 1 and
                  Map.get(callers, g, MapSet.new()) == MapSet.new([fname])
              end)

            if peers == [], do: acc, else: Map.put(acc, fname, MapSet.new(peers))
          else
            acc
          end

        _, acc ->
          acc
      end)

    if map_size(peer_inlines) == 0 do
      {funs, counter}
    else
      {rev, ctr} =
        Enum.reduce(funs, {[], counter}, fn f, {acc, ctr} ->
          case Map.get(peer_inlines, f.name) do
            nil ->
              {[f | acc], ctr}

            peers ->
              elig =
                Map.new(funs, fn g ->
                  {g.name, {MapSet.member?(peers, g.name), 0}}
                end)

              {body2, chg, _csz, ctr} = inline_term(f.body, f.name, 0, known, elig, ctr)
              {body2, ctr} = if chg, do: simplify_ir(body2, schema, ctr), else: {body2, ctr}
              {[%{f | body: body2} | acc], ctr}
          end
        end)

      {Enum.reverse(rev), ctr}
    end
  end

  # Lift match/let out of the last argument of a self-tail-call when a branch
  # returns the unchanged last parameter (e.g. scan-headers, bubble, parse-adds),
  # so the unchanged branch skips copying the large state struct completely.
  defp lift_tco_tail_args(funs, counter) do
    classes = classify_funs(funs)

    {rev, _ctr} =
      Enum.reduce(funs, {[], counter}, fn f, {acc, ctr} ->
        if Map.fetch!(classes, f.name) == :tco and length(f.params) >= 2 do
          last_param = f.params |> List.last() |> Muro.IR.param_name()
          init_lays = f.params |> Enum.drop(-1) |> Enum.map(&Muro.IR.param_lay/1)
          {body2, ctr} = lift_tail_tm(f.body, f.name, last_param, init_lays, ctr)
          {[%{f | body: body2} | acc], ctr}
        else
          {[f | acc], ctr}
        end
      end)

    Enum.reverse(rev)
  end

  defp lift_tail_tm({:let, name, lay, g, val, body}, self, lp, ilays, ctr) do
    {body2, ctr} = lift_tail_tm(body, self, lp, ilays, ctr)
    {{:let, name, lay, g, val, body2}, ctr}
  end

  defp lift_tail_tm({:letp, a, b, scrut, body}, self, lp, ilays, ctr) do
    {body2, ctr} = lift_tail_tm(body, self, lp, ilays, ctr)
    {{:letp, a, b, scrut, body2}, ctr}
  end

  defp lift_tail_tm({:match, scrut, arms}, self, lp, ilays, ctr) do
    {rev_arms, ctr} =
      Enum.reduce(arms, {[], ctr}, fn {:arm, ctor, binders, body}, {acc, c} ->
        {body2, c} =
          if lp in binders, do: {body, c}, else: lift_tail_tm(body, self, lp, ilays, c)

        {[{:arm, ctor, binders, body2} | acc], c}
      end)

    {{:match, scrut, Enum.reverse(rev_arms)}, ctr}
  end

  defp lift_tail_tm({:call, name, args} = orig, self, lp, ilays, ctr)
       when name == self and length(args) >= 2 do
    init_args = Enum.drop(args, -1)
    last_arg = List.last(args)

    if liftable_last_arg?(last_arg, lp) do
      bound_in_last = bound_names_in(last_arg, MapSet.new())

      {rev_init_refs, lets, ctr} =
        init_args
        |> Enum.zip(ilays)
        |> Enum.reduce({[], [], ctr}, fn {arg, lay}, {refs, lets, c} ->
          needs_bind? =
            case arg do
              {:var, v} -> MapSet.member?(bound_in_last, v)
              _ -> not trivial_pure?(arg)
            end

          if needs_bind? do
            fresh = "__lt#{c}"
            {[{:var, fresh} | refs], [{fresh, lay, arg} | lets], c + 1}
          else
            {[arg | refs], lets, c}
          end
        end)

      init_refs = Enum.reverse(rev_init_refs)
      pushed = push_tail_call(last_arg, self, init_refs)

      wrapped =
        Enum.reduce(lets, pushed, fn {fresh, lay, arg}, acc ->
          {:let, fresh, lay, :reuse, arg, acc}
        end)

      {wrapped, ctr}
    else
      {orig, ctr}
    end
  end

  defp lift_tail_tm(other, _self, _lp, _ilays, ctr), do: {other, ctr}

  defp liftable_last_arg?({:match, _, _} = tm, lp), do: branch_returns_var?(tm, lp)
  defp liftable_last_arg?({:let, _, _, _, _, _} = tm, lp), do: branch_returns_var?(tm, lp)
  defp liftable_last_arg?(_, _lp), do: false

  defp branch_returns_var?({:var, v}, lp), do: v == lp

  defp branch_returns_var?({:let, name, _l, _g, _val, body}, lp) do
    name != lp and branch_returns_var?(body, lp)
  end

  defp branch_returns_var?({:letp, a, b, _scrut, body}, lp) do
    lp not in [a, b] and branch_returns_var?(body, lp)
  end

  defp branch_returns_var?({:match, _scrut, arms}, lp) do
    Enum.any?(arms, fn {:arm, _, binders, body} ->
      lp not in binders and branch_returns_var?(body, lp)
    end)
  end

  defp branch_returns_var?(_, _lp), do: false

  defp bound_names_in({:let, name, _l, _g, val, body}, acc) do
    acc = MapSet.put(acc, name)
    acc = bound_names_in(val, acc)
    bound_names_in(body, acc)
  end

  defp bound_names_in({:letp, a, b, scrut, body}, acc) do
    acc = acc |> MapSet.put(a) |> MapSet.put(b)
    acc = bound_names_in(scrut, acc)
    bound_names_in(body, acc)
  end

  defp bound_names_in({:match, scrut, arms}, acc) do
    acc = bound_names_in(scrut, acc)

    Enum.reduce(arms, acc, fn {:arm, _, binders, body}, a ->
      a = Enum.reduce(binders, a, &MapSet.put(&2, &1))
      bound_names_in(body, a)
    end)
  end

  defp bound_names_in(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &bound_names_in/2)
  end

  defp bound_names_in(t, acc) when is_list(t), do: Enum.reduce(t, acc, &bound_names_in/2)
  defp bound_names_in(_, acc), do: acc

  defp push_tail_call({:let, name, lay, g, val, body}, self, init_refs) do
    {:let, name, lay, g, val, push_tail_call(body, self, init_refs)}
  end

  defp push_tail_call({:letp, a, b, scrut, body}, self, init_refs) do
    {:letp, a, b, scrut, push_tail_call(body, self, init_refs)}
  end

  defp push_tail_call({:match, scrut, arms}, self, init_refs) do
    arms2 =
      Enum.map(arms, fn {:arm, ctor, binders, body} ->
        {:arm, ctor, binders, push_tail_call(body, self, init_refs)}
      end)

    {:match, scrut, arms2}
  end

  defp push_tail_call(leaf, self, init_refs) do
    {:call, self, init_refs ++ [leaf]}
  end

  defp inline_term({:let, name, lay, g, val, body}, self, csz, known, elig, ctr) do
    {val2, c1, csz, ctr} = inline_term(val, self, csz, known, elig, ctr)
    {body2, c2, csz, ctr} = inline_term(body, self, csz, known, elig, ctr)
    {{:let, name, lay, g, val2, body2}, c1 or c2, csz, ctr}
  end

  defp inline_term({:letp, a, b, scrut, body}, self, csz, known, elig, ctr) do
    {scrut2, c1, csz, ctr} = inline_term(scrut, self, csz, known, elig, ctr)
    {body2, c2, csz, ctr} = inline_term(body, self, csz, known, elig, ctr)
    {{:letp, a, b, scrut2, body2}, c1 or c2, csz, ctr}
  end

  defp inline_term({:match, scrut, arms}, self, csz, known, elig, ctr) do
    {scrut2, c1, csz, ctr} = inline_term(scrut, self, csz, known, elig, ctr)

    {rev_arms, c2, csz, ctr} =
      Enum.reduce(arms, {[], false, csz, ctr}, fn {:arm, ctor, binders, body},
                                                  {acc, chg, sz, ctr} ->
        {body2, bc, sz, ctr} = inline_term(body, self, sz, known, elig, ctr)
        {[{:arm, ctor, binders, body2} | acc], chg or bc, sz, ctr}
      end)

    {{:match, scrut2, Enum.reverse(rev_arms)}, c1 or c2, csz, ctr}
  end

  defp inline_term({:call, name, args}, self, csz, known, elig, ctr) when is_binary(name) do
    {args2, c1, csz, ctr} = inline_list(args, self, csz, known, elig, ctr)

    case Map.get(elig, name) do
      {true, callee_sz}
      when name != self and
             (callee_sz <= @inline_tiny_limit or csz + callee_sz <= @inline_caller_cap) ->
        callee = Map.fetch!(known, name)

        if length(callee.params) == length(args2) do
          {inlined, ctr} = instantiate_inline(callee, args2, ctr)
          {inlined, true, csz + callee_sz, ctr}
        else
          {{:call, name, args2}, c1, csz, ctr}
        end

      _ ->
        {{:call, name, args2}, c1, csz, ctr}
    end
  end

  defp inline_term(t, self, csz, known, elig, ctr) when is_tuple(t) do
    {list2, chg, csz, ctr} = inline_list(Tuple.to_list(t), self, csz, known, elig, ctr)
    {List.to_tuple(list2), chg, csz, ctr}
  end

  defp inline_term(t, self, csz, known, elig, ctr) when is_list(t) do
    inline_list(t, self, csz, known, elig, ctr)
  end

  defp inline_term(t, _self, csz, _known, _elig, ctr), do: {t, false, csz, ctr}

  defp inline_list(list, self, csz, known, elig, ctr) do
    {rev, chg, csz, ctr} =
      Enum.reduce(list, {[], false, csz, ctr}, fn el, {acc, c, sz, ctr} ->
        {el2, ec, sz, ctr} = inline_term(el, self, sz, known, elig, ctr)
        {[el2 | acc], c or ec, sz, ctr}
      end)

    {Enum.reverse(rev), chg, csz, ctr}
  end

  defp instantiate_inline(callee, args, ctr) do
    {subst, lets, ctr} =
      callee.params
      |> Enum.zip(args)
      |> Enum.reduce({%{}, [], ctr}, fn {param, arg}, {sub, lets, ctr} ->
        pname = Muro.IR.param_name(param)
        play = Muro.IR.param_lay(param)

        if trivial_pure?(arg) do
          {Map.put(sub, pname, arg), lets, ctr}
        else
          fresh = "#v#{ctr}"
          {Map.put(sub, pname, {:var, fresh}), [{fresh, play, arg} | lets], ctr + 1}
        end
      end)

    {body, ctr} = alpha_subst(callee.body, subst, ctr)

    wrapped =
      Enum.reduce(lets, body, fn {fresh, lay, arg}, acc ->
        {:let, fresh, lay, :reuse, arg, acc}
      end)

    {wrapped, ctr}
  end

  defp alpha_subst({:var, name}, sub, ctr) do
    {Map.get(sub, name, {:var, name}), ctr}
  end

  defp alpha_subst({:let, name, lay, g, val, body}, sub, ctr) do
    {val2, ctr} = alpha_subst(val, sub, ctr)
    fresh = "#v#{ctr}"
    sub2 = Map.put(sub, name, {:var, fresh})
    {body2, ctr} = alpha_subst(body, sub2, ctr + 1)
    {{:let, fresh, lay, g, val2, body2}, ctr}
  end

  defp alpha_subst({:letp, a, b, scrut, body}, sub, ctr) do
    {scrut2, ctr} = alpha_subst(scrut, sub, ctr)
    fa = "#v#{ctr}"
    fb = "#v#{ctr + 1}"
    sub2 = sub |> Map.put(a, {:var, fa}) |> Map.put(b, {:var, fb})
    {body2, ctr} = alpha_subst(body, sub2, ctr + 2)
    {{:letp, fa, fb, scrut2, body2}, ctr}
  end

  defp alpha_subst({:match, scrut, arms}, sub, ctr) do
    {scrut2, ctr} = alpha_subst(scrut, sub, ctr)

    {rev_arms, ctr} =
      Enum.reduce(arms, {[], ctr}, fn {:arm, ctor, binders, body}, {acc, ctr} ->
        {rev_b, sub2, ctr} =
          Enum.reduce(binders, {[], sub, ctr}, fn b, {bs, s, c} ->
            fb = "#v#{c}"
            {[fb | bs], Map.put(s, b, {:var, fb}), c + 1}
          end)

        {body2, ctr} = alpha_subst(body, sub2, ctr)
        {[{:arm, ctor, Enum.reverse(rev_b), body2} | acc], ctr}
      end)

    {{:match, scrut2, Enum.reverse(rev_arms)}, ctr}
  end

  defp alpha_subst(t, sub, ctr) when is_tuple(t) do
    {list2, ctr} = alpha_subst_list(Tuple.to_list(t), sub, ctr)
    {List.to_tuple(list2), ctr}
  end

  defp alpha_subst(t, sub, ctr) when is_list(t), do: alpha_subst_list(t, sub, ctr)
  defp alpha_subst(t, _sub, ctr), do: {t, ctr}

  defp alpha_subst_list(list, sub, ctr) do
    {rev, ctr} =
      Enum.reduce(list, {[], ctr}, fn el, {acc, c} ->
        {el2, c} = alpha_subst(el, sub, c)
        {[el2 | acc], c}
      end)

    {Enum.reverse(rev), ctr}
  end

  defp simplify_ir({:let, _name, :erased, _g, _val, body}, schema, ctr) do
    simplify_ir(body, schema, ctr)
  end

  defp simplify_ir({:let, name, lay, g, val, body}, schema, ctr) do
    {val, ctr} = simplify_ir(val, schema, ctr)

    if trivial_pure?(val) do
      {body2, ctr} = alpha_subst(body, %{name => val}, ctr)
      simplify_ir(body2, schema, ctr)
    else
      {body, ctr} = simplify_ir(body, schema, ctr)

      if pure_no_trap?(val) and not var_free_in?(name, body) do
        {body, ctr}
      else
        {{:let, name, lay, g, val, body}, ctr}
      end
    end
  end

  defp simplify_ir({:letp, a, b, scrut, body}, schema, ctr) do
    {scrut, ctr} = simplify_ir(scrut, schema, ctr)

    case scrut do
      {:pair, va, vb} ->
        if trivial_pure?(va) and trivial_pure?(vb) do
          sub = %{} |> Map.put(a, va) |> Map.put(b, vb)
          {body2, ctr} = alpha_subst(body, sub, ctr)
          simplify_ir(body2, schema, ctr)
        else
          {body2, ctr} = simplify_ir(body, schema, ctr)
          {{:letp, a, b, scrut, body2}, ctr}
        end

      _ ->
        {body2, ctr} = simplify_ir(body, schema, ctr)
        {{:letp, a, b, scrut, body2}, ctr}
    end
  end

  defp simplify_ir({:match, scrut, arms}, schema, ctr) do
    {scrut, ctr} = simplify_ir(scrut, schema, ctr)

    case scrut do
      {:wrd, _k, true, []} ->
        arms |> arm!("wtrue") |> arm_body() |> simplify_ir(schema, ctr)

      {:wrd, _k, false, []} ->
        arms |> arm!("wfalse") |> arm_body() |> simplify_ir(schema, ctr)

      {:wrd, _k, :none, []} ->
        arms |> arm!("wnone") |> arm_body() |> simplify_ir(schema, ctr)

      {:wrd, k, :some, [v]} ->
        some_arm = arm!(arms, "wsome")
        [binder] = suc_binders(some_arm)
        body = arm_body(some_arm)

        if trivial_pure?(v) do
          {body2, ctr} = alpha_subst(body, %{binder => v}, ctr)
          simplify_ir(body2, schema, ctr)
        else
          lay =
            case k do
              {:optk, wk} -> word_lay(wk)
              {:opt, pl} -> pl
              other when is_atom(other) -> word_lay(other)
              other -> other
            end

          fresh = "#v#{ctr}"
          {body2, ctr} = alpha_subst(body, %{binder => {:var, fresh}}, ctr + 1)
          simplify_ir({:let, fresh, lay, :reuse, v, body2}, schema, ctr)
        end

      {:con, data, ctor_name, fields} ->
        case Enum.find(arms, fn {:arm, n, _, _} -> n == ctor_name end) do
          {:arm, _, binders, body} ->
            {_idx, spec} = ctor(schema, data, ctor_name)

            if length(binders) == length(fields) and length(fields) == length(spec.fields) do
              {sub, lets, ctr} =
                Enum.zip([binders, spec.fields, fields])
                |> Enum.reduce({%{}, [], ctr}, fn {b, lay, fval}, {s, ls, c} ->
                  if trivial_pure?(fval) do
                    {Map.put(s, b, fval), ls, c}
                  else
                    fresh = "#v#{c}"
                    {Map.put(s, b, {:var, fresh}), [{fresh, lay, fval} | ls], c + 1}
                  end
                end)

              {body2, ctr} = alpha_subst(body, sub, ctr)

              wrapped =
                Enum.reduce(lets, body2, fn {fresh, lay, fval}, acc ->
                  {:let, fresh, lay, :reuse, fval, acc}
                end)

              simplify_ir(wrapped, schema, ctr)
            else
              {arms2, ctr} = simplify_arms(arms, schema, ctr)
              {{:match, scrut, arms2}, ctr}
            end

          nil ->
            {arms2, ctr} = simplify_arms(arms, schema, ctr)
            {{:match, scrut, arms2}, ctr}
        end

      _ ->
        {arms2, ctr} = simplify_arms(arms, schema, ctr)
        {{:match, scrut, arms2}, ctr}
    end
  end

  defp simplify_ir(t, schema, ctr) when is_tuple(t) do
    {list2, ctr} = simplify_list(Tuple.to_list(t), schema, ctr)
    {List.to_tuple(list2), ctr}
  end

  defp simplify_ir(t, schema, ctr) when is_list(t), do: simplify_list(t, schema, ctr)
  defp simplify_ir(t, _schema, ctr), do: {t, ctr}

  defp fold_prefix_match({:wrd, :u64, :le, [{:blen, p}, {:blen, s}]}, arms) do
    wtrue = Enum.find(arms, &match?({:arm, "wtrue", [], _}, &1))
    wfalse = Enum.find(arms, &match?({:arm, "wfalse", [], _}, &1))

    case {wtrue, wfalse, arms} do
      {{:arm, "wtrue", [], eq}, {:arm, "wfalse", [], {:wrd, _, false, []}}, [_, _]} ->
        if prefix_eq_terms?(eq, s, p), do: {:ok, eq}, else: :keep

      _ ->
        :keep
    end
  end

  defp fold_prefix_match(_, _), do: :keep

  defp prefix_eq_terms?(
         {:beq, {:bsub, s, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, p}}, p},
         s,
         p
       ),
       do: true

  defp prefix_eq_terms?(
         {:beq, p, {:bsub, s, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, p}}},
         s,
         p
       ),
       do: true

  defp prefix_eq_terms?(_, _, _), do: false

  defp simplify_list(list, schema, ctr) do
    {rev, ctr} =
      Enum.reduce(list, {[], ctr}, fn el, {acc, c} ->
        {el2, c} = simplify_ir(el, schema, c)
        {[el2 | acc], c}
      end)

    {Enum.reverse(rev), ctr}
  end

  defp simplify_arms(arms, schema, ctr) do
    {rev, ctr} =
      Enum.reduce(arms, {[], ctr}, fn {:arm, ctor, binders, body}, {acc, c} ->
        {body2, c} = simplify_ir(body, schema, c)
        {[{:arm, ctor, binders, body2} | acc], c}
      end)

    {Enum.reverse(rev), ctr}
  end

  defp trivial_pure?({:var, _}), do: true
  defp trivial_pure?(:ze), do: true
  defp trivial_pure?(:tt), do: true
  defp trivial_pure?({:nat, _}), do: true
  defp trivial_pure?({:byt, _}), do: true
  defp trivial_pure?({:str, _}), do: true
  defp trivial_pure?({:wrd, _, {:lit, _, _}, []}), do: true
  defp trivial_pure?({:wrd, _, true, []}), do: true
  defp trivial_pure?({:wrd, _, false, []}), do: true
  defp trivial_pure?(_), do: false

  defp pure_no_trap?({:var, _}), do: true
  defp pure_no_trap?(:ze), do: true
  defp pure_no_trap?(:tt), do: true
  defp pure_no_trap?({:nat, _}), do: true
  defp pure_no_trap?({:byt, _}), do: true
  defp pure_no_trap?({:str, _}), do: true
  defp pure_no_trap?({:wrd, _, _, args}), do: Enum.all?(args, &pure_no_trap?/1)
  defp pure_no_trap?({:con, _, _, fields}), do: Enum.all?(fields, &pure_no_trap?/1)
  defp pure_no_trap?({:pair, a, b}), do: pure_no_trap?(a) and pure_no_trap?(b)
  defp pure_no_trap?({:blen, a}), do: pure_no_trap?(a)
  defp pure_no_trap?({:slen, a}), do: pure_no_trap?(a)
  defp pure_no_trap?({:beq, a, b}), do: pure_no_trap?(a) and pure_no_trap?(b)
  defp pure_no_trap?({:seq, a, b}), do: pure_no_trap?(a) and pure_no_trap?(b)
  defp pure_no_trap?({:bsub, s, o, l}), do: Enum.all?([s, o, l], &pure_no_trap?/1)
  defp pure_no_trap?({:bget, s, i}), do: pure_no_trap?(s) and pure_no_trap?(i)
  defp pure_no_trap?({:btil, s, b}), do: pure_no_trap?(s) and pure_no_trap?(b)
  defp pure_no_trap?({:baft, s, b}), do: pure_no_trap?(s) and pure_no_trap?(b)
  defp pure_no_trap?({:bunc, s}), do: pure_no_trap?(s)
  defp pure_no_trap?({:sbytes, s}), do: pure_no_trap?(s)
  defp pure_no_trap?(_), do: false

  defp var_free_in?(target, {:var, name}), do: name == target

  defp var_free_in?(target, {:let, name, _lay, _g, val, body}) do
    var_free_in?(target, val) or (name != target and var_free_in?(target, body))
  end

  defp var_free_in?(target, {:letp, a, b, scrut, body}) do
    var_free_in?(target, scrut) or (target not in [a, b] and var_free_in?(target, body))
  end

  defp var_free_in?(target, {:match, scrut, arms}) do
    var_free_in?(target, scrut) or
      Enum.any?(arms, fn {:arm, _, binders, body} ->
        target not in binders and var_free_in?(target, body)
      end)
  end

  defp var_free_in?(target, t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&var_free_in?(target, &1))
  end

  defp var_free_in?(target, t) when is_list(t), do: Enum.any?(t, &var_free_in?(target, &1))
  defp var_free_in?(_, _), do: false

  defp ir_size({:con, _d, _c, fields}) do
    1 + div(length(fields), 4) + Enum.reduce(fields, 0, &(ir_size(&1) + &2))
  end

  defp ir_size({:match, scrut, arms}) do
    1 + ir_size(scrut) +
      Enum.reduce(arms, 0, fn {:arm, _, _, body}, acc -> acc + 1 + ir_size(body) end)
  end

  defp ir_size({:let, _n, :erased, _g, _v, body}), do: ir_size(body)
  defp ir_size({:let, _n, _l, _g, val, body}), do: 1 + ir_size(val) + ir_size(body)
  defp ir_size({:letp, _a, _b, scrut, body}), do: 1 + ir_size(scrut) + ir_size(body)
  defp ir_size({:call, _name, args}), do: 2 + Enum.reduce(args, 0, &(ir_size(&1) + &2))
  defp ir_size({:wrd, _k, _op, args}), do: 1 + Enum.reduce(args, 0, &(ir_size(&1) + &2))

  defp ir_size({:bcat, _, _} = tm) do
    parts = flatten_cat(tm, :slice)
    base = if length(parts) >= 2, do: 14 + 4 * length(parts), else: 0
    base + Enum.reduce(parts, 0, &(ir_size(&1) + &2))
  end

  defp ir_size({:scat, _, _} = tm) do
    parts = flatten_cat(tm, :string)
    base = if length(parts) >= 2, do: 14 + 4 * length(parts), else: 0
    base + Enum.reduce(parts, 0, &(ir_size(&1) + &2))
  end

  defp ir_size({:btil, s, b}), do: 12 + ir_size(s) + ir_size(b)
  defp ir_size({:baft, s, b}), do: 12 + ir_size(s) + ir_size(b)

  defp ir_size(t) when is_tuple(t) do
    1 + (t |> Tuple.to_list() |> Enum.reduce(0, &(ir_size(&1) + &2)))
  end

  defp ir_size(t) when is_list(t), do: Enum.reduce(t, 0, &(ir_size(&1) + &2))
  defp ir_size(_), do: 1

  defp count_call_sites(funs) do
    Enum.reduce(funs, %{}, fn f, acc -> count_calls_tm(f.body, acc) end)
  end

  defp count_calls_tm({:call, name, args}, acc) when is_binary(name) do
    acc = Map.update(acc, name, 1, &(&1 + 1))
    Enum.reduce(args, acc, &count_calls_tm/2)
  end

  defp count_calls_tm(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &count_calls_tm/2)
  end

  defp count_calls_tm(t, acc) when is_list(t), do: Enum.reduce(t, acc, &count_calls_tm/2)
  defp count_calls_tm(_, acc), do: acc

  defp call_sites_by_caller(funs) do
    Enum.reduce(funs, %{}, fn f, acc ->
      callees = collect_callees(f.body, MapSet.new())

      Enum.reduce(callees, acc, fn callee, a ->
        Map.update(a, callee, MapSet.new([f.name]), &MapSet.put(&1, f.name))
      end)
    end)
  end

  defp collect_callees({:call, name, args}, acc) when is_binary(name) do
    Enum.reduce(args, MapSet.put(acc, name), &collect_callees/2)
  end

  defp collect_callees(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &collect_callees/2)
  end

  defp collect_callees(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect_callees/2)
  defp collect_callees(_, acc), do: acc

  # Two exported runs that share an internal helper would be packed into
  # one PROCEDURE DIVISION, because the helper is an undirected bridge.
  # Clone each shared internal once per exported caller so the hot run
  # stays a separate program from the cold one. A call to another
  # exported run stays a named call; that pair shares one program, and
  # the call is PERFORM.
  defp split_shared_internals(funs, classes) do
    by_name = Map.new(funs, &{&1.name, &1})
    exports = for f <- funs, Map.get(f, :export, true), do: f.name

    if length(exports) < 2 do
      funs
    else
      export_set = MapSet.new(exports)

      # Recursive functions are always emitted as standalone IS RECURSIVE
      # programs, never packed into a shared PROCEDURE DIVISION, so they
      # act as program boundaries and must not be cloned.
      boundary_set =
        Enum.reduce(funs, export_set, fn f, acc ->
          if Map.fetch!(classes, f.name) == :recursive do
            MapSet.put(acc, f.name)
          else
            acc
          end
        end)

      adj =
        Map.new(funs, fn f ->
          {f.name, f.body |> collect_callees(MapSet.new()) |> MapSet.to_list()}
        end)

      reaches =
        Map.new(exports, fn exp ->
          {exp, reach_internals([exp], MapSet.new(), adj, boundary_set)}
        end)

      users =
        Enum.reduce(reaches, %{}, fn {exp, names}, acc ->
          Enum.reduce(names, acc, fn name, acc ->
            if MapSet.member?(boundary_set, name) do
              acc
            else
              Map.update(acc, name, [exp], &[exp | &1])
            end
          end)
        end)

      shared =
        users
        |> Enum.filter(fn {_name, exps} -> length(exps) > 1 end)
        |> Map.new(fn {name, exps} -> {name, exps} end)

      if shared == %{} do
        funs
      else
        renames =
          Map.new(shared, fn {name, exps} ->
            {name, Map.new(exps, fn exp -> {exp, clone_name(name, exp)} end)}
          end)

        clones =
          Enum.flat_map(shared, fn {name, exps} ->
            src = Map.fetch!(by_name, name)

            Enum.map(exps, fn exp ->
              map = Map.new(renames, fn {g, per} -> {g, Map.get(per, exp, g)} end)
              %{src | name: Map.fetch!(map, name), body: rename_calls(src.body, map)}
            end)
          end)

        rewritten =
          Enum.map(funs, fn f ->
            owner = owner_export(f.name, reaches, export_set)

            if owner == nil do
              f
            else
              map =
                Map.new(renames, fn {g, per} ->
                  {g, Map.get(per, owner, g)}
                end)

              if map == %{} do
                f
              else
                %{f | body: rename_calls(f.body, map)}
              end
            end
          end)

        # Shared originals are no longer called. drop_dead removes them.
        rewritten ++ clones
      end
    end
  end

  # Clones copy the source function's PROGRAM-ID. When a clone is emitted as
  # its own program (for example a self-tail helper cloned for two IS
  # RECURSIVE exports), repeated ids are a redefinition. Give every later
  # function that repeats an id a fresh one claimed from its own name.
  defp unique_clone_ids(funs, ids) do
    taken =
      Enum.reduce(funs, MapSet.union(MapSet.new(@reserved_ids), ids), fn f, acc ->
        MapSet.put(acc, Map.fetch!(f, :id))
      end)

    {rev, _seen, _taken} =
      Enum.reduce(funs, {[], MapSet.new(), taken}, fn f, {acc, seen, taken} ->
        id = Map.fetch!(f, :id)

        if MapSet.member?(seen, id) do
          fresh = claim(sanitize(f.name), taken)
          {[%{f | id: fresh} | acc], seen, MapSet.put(taken, fresh)}
        else
          {[f | acc], MapSet.put(seen, id), taken}
        end
      end)

    Enum.reverse(rev)
  end

  defp owner_export(name, reaches, export_set) do
    cond do
      MapSet.member?(export_set, name) ->
        name

      true ->
        Enum.find_value(reaches, fn {exp, names} ->
          if MapSet.member?(names, name), do: exp
        end)
    end
  end

  defp clone_name(name, exp) do
    base = name <> "@" <> exp

    if byte_size(base) <= 60,
      do: base,
      else: name <> "@" <> Integer.to_string(:erlang.phash2(exp), 16)
  end

  defp reach_internals([], seen, _adj, _exports), do: seen

  defp reach_internals([name | rest], seen, adj, exports) do
    if MapSet.member?(seen, name) do
      reach_internals(rest, seen, adj, exports)
    else
      seen = MapSet.put(seen, name)

      more =
        adj
        |> Map.get(name, [])
        |> Enum.reject(&(MapSet.member?(exports, &1) and &1 != name))

      reach_internals(more ++ rest, seen, adj, exports)
    end
  end

  defp rename_calls({:call, name, args}, map) when is_binary(name) do
    {:call, Map.get(map, name, name), Enum.map(args, &rename_calls(&1, map))}
  end

  defp rename_calls(t, map) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rename_calls(&1, map)) |> List.to_tuple()
  end

  defp rename_calls(t, map) when is_list(t), do: Enum.map(t, &rename_calls(&1, map))
  defp rename_calls(t, _map), do: t

  defp drop_dead_internals(funs) do
    roots =
      for f <- funs, Map.get(f, :export, true), do: f.name

    known = Map.new(funs, &{&1.name, &1})
    live = close_ir_calls(roots, MapSet.new(), known)
    Enum.filter(funs, &MapSet.member?(live, &1.name))
  end

  defp close_ir_calls([], seen, _known), do: seen

  defp close_ir_calls([name | rest], seen, known) do
    if MapSet.member?(seen, name) do
      close_ir_calls(rest, seen, known)
    else
      seen = MapSet.put(seen, name)

      more =
        case Map.get(known, name) do
          nil -> []
          f -> f.body |> collect_callees(MapSet.new()) |> MapSet.to_list()
        end

      close_ir_calls(more ++ rest, seen, known)
    end
  end

  # -- program packing and emission ----------------------------------------

  defp emit_all(funs, known, classes, schema, used_ids) do
    rec_funs = Enum.filter(funs, &(Map.fetch!(classes, &1.name) == :recursive))
    nonrec_funs = Enum.reject(funs, &(Map.fetch!(classes, &1.name) == :recursive))
    nonrec_set = MapSet.new(nonrec_funs, & &1.name)

    comps = nonrec_components(nonrec_funs, nonrec_set, classes)

    outside_called = outside_called_members(funs, comps)

    # Pre-assign unique ENTRY names for secondary exported functions in packed
    # components, and for packed internal members (such as a cloned helper) that
    # a caller outside the component reaches with CALL.
    {entry_map, _used} =
      Enum.reduce(comps, {%{}, used_ids}, fn comp, {emap, used} ->
        if length(comp) <= 1 do
          {emap, used}
        else
          host = pick_host(comp, nonrec_set)

          others =
            Enum.filter(comp, fn g ->
              g.name != host.name and
                (Map.get(g, :export, true) or MapSet.member?(outside_called, g.name))
            end)

          Enum.reduce(others, {emap, used}, fn g, {em, u} ->
            eid = claim(sanitize("MI-" <> g.id), u)
            {Map.put(em, g.name, eid), MapSet.put(u, eid)}
          end)
        end
      end)

    {nonrec_texts, need1} =
      Enum.reduce(comps, {[], false}, fn comp, {acc, need} ->
        case comp do
          [fun] ->
            {text, n} = emit_standalone_nonrec(fun, known, classes, schema)
            {[text | acc], need or n}

          many ->
            {texts, n} =
              emit_packed_component(many, known, classes, schema, entry_map, outside_called)

            {Enum.reverse(texts) ++ acc, need or n}
        end
      end)

    {rec_texts, need2} =
      Enum.reduce(rec_funs, {[], need1}, fn fun, {acc, need} ->
        {text, n} = emit_recursive_fun(fun, known, schema)
        {[text | acc], need or n}
      end)

    {Enum.reverse(nonrec_texts) ++ Enum.reverse(rec_texts), need2}
  end

  # Names of packed non-recursive members that some function outside their
  # component calls. Recursive programs are standalone, so their calls count
  # as outside calls. Such a member needs an ENTRY and a wrapper PROGRAM-ID,
  # because a paragraph cannot be the target of CALL.
  defp outside_called_members(funs, comps) do
    comp_of =
      comps
      |> Enum.with_index()
      |> Enum.flat_map(fn {comp, i} -> Enum.map(comp, &{&1.name, i}) end)
      |> Map.new()

    Enum.reduce(funs, MapSet.new(), fn f, acc ->
      caller = Map.get(comp_of, f.name)

      f.body
      |> collect_callees(MapSet.new())
      |> Enum.reduce(acc, fn c, a ->
        case Map.fetch(comp_of, c) do
          {:ok, ci} when ci != caller -> MapSet.put(a, c)
          _ -> a
        end
      end)
    end)
  end

  defp nonrec_components(nonrec_funs, nonrec_set, _classes) do
    undirected =
      Enum.reduce(nonrec_funs, %{}, fn f, acc ->
        callees =
          f.body
          |> collect_callees(MapSet.new())
          |> Enum.filter(&MapSet.member?(nonrec_set, &1))

        # An exported run that calls another shares that program, so the
        # call is PERFORM. A shared internal helper is cloned per caller
        # first, which keeps two exports that do not call each other apart.
        Enum.reduce(callees, acc, fn c, a ->
          a
          |> Map.update(f.name, MapSet.new([c]), &MapSet.put(&1, c))
          |> Map.update(c, MapSet.new([f.name]), &MapSet.put(&1, f.name))
        end)
      end)

    by_name = Map.new(nonrec_funs, &{&1.name, &1})
    order = Enum.with_index(nonrec_funs) |> Map.new(fn {f, i} -> {f.name, i} end)

    {comps, _visited} =
      Enum.reduce(nonrec_funs, {[], MapSet.new()}, fn f, {acc, vis} ->
        if MapSet.member?(vis, f.name) do
          {acc, vis}
        else
          {members, vis} = bfs_undirected([f.name], vis, undirected, [])

          ordered =
            members
            |> Enum.sort_by(&Map.fetch!(order, &1))
            |> Enum.map(&Map.fetch!(by_name, &1))

          {[ordered | acc], vis}
        end
      end)

    Enum.reverse(comps)
  end

  defp bfs_undirected([], vis, _adj, acc), do: {acc, vis}

  defp bfs_undirected([u | rest], vis, adj, acc) do
    if MapSet.member?(vis, u) do
      bfs_undirected(rest, vis, adj, acc)
    else
      vis = MapSet.put(vis, u)
      nbrs = Map.get(adj, u, MapSet.new()) |> MapSet.to_list()
      bfs_undirected(nbrs ++ rest, vis, adj, [u | acc])
    end
  end

  defp pick_host(comp, _nonrec_set) do
    comp_set = MapSet.new(comp, & &1.name)

    in_deg =
      Enum.reduce(comp, Map.new(comp, &{&1.name, 0}), fn f, acc ->
        f.body
        |> collect_callees(MapSet.new())
        |> Enum.filter(&(MapSet.member?(comp_set, &1) and &1 != f.name))
        |> Enum.reduce(acc, fn c, a -> Map.update!(a, c, &(&1 + 1)) end)
      end)

    roots = Enum.filter(comp, &(Map.fetch!(in_deg, &1.name) == 0))
    if roots == [], do: hd(comp), else: List.last(roots)
  end

  # -- standalone non-recursive / self-TCO PROGRAM-ID ----------------------

  defp emit_standalone_nonrec(fun, known, classes, schema) do
    tco? = Map.fetch!(classes, fun.name) == :tco
    params = Enum.with_index(fun.params, 1)
    need_views = fun_uses_views?(fun, schema)
    arena = analyze_arena([fun], known, classes, schema)
    tco_info = Map.fetch!(arena.tco_info, fun.name)
    need_arena = arena.need_arena
    arena_cap = arena.arena_cap
    gc_buf_cap = arena.gc_buf_cap
    need_gc = tco? and need_arena and tco_info.need_gc

    # Direct access to P1..Pn for scalar non-TCO params; import compound/TCO params into A1..Ak.
    param_info =
      Enum.map(params, fn {p, i} ->
        lay = Muro.IR.param_lay(p)
        needs_local? = tco? or needs_abi_conv?(lay)
        place = if needs_local?, do: "A#{i}", else: "P#{i}"
        {Muro.IR.param_name(p), lay, i, place, needs_local?}
      end)

    ret_needs_local? = needs_abi_conv?(fun.ret)
    ret_place = if ret_needs_local?, do: "R0", else: "RET"
    direct_ext = direct_ext_spec(fun, "RET", "R0", schema)

    locals =
      for({_n, lay, _i, place, true} <- param_info, do: {place, lay}) ++
        if(ret_needs_local?, do: [{"R0", fun.ret}], else: [])

    places =
      Enum.reduce(param_info, %{"RET" => fun.ret}, fn {_n, lay, i, place, nl?}, acc ->
        acc = index_places("P#{i}", lay, schema, acc)
        if nl?, do: index_places(place, lay, schema, acc), else: acc
      end)
      |> then(fn acc ->
        acc = index_places("RET", fun.ret, schema, acc)
        if ret_needs_local?, do: index_places("R0", fun.ret, schema, acc), else: acc
      end)

    st = %{
      env: Map.new(param_info, fn {n, _l, _i, place, _nl} -> {n, place} end),
      lays: Map.new(param_info, fn {n, l, _i, _place, _nl} -> {n, l} end),
      places: places,
      locals: Enum.reverse(locals),
      ext_locals: [],
      lines: [],
      tmp: 0,
      tmp_prefix: "",
      fun: fun.name,
      schema: schema,
      known: known,
      need_bit: false,
      need_views: need_views,
      need_arena: need_arena,
      arena_cap: arena_cap,
      gc_buf_cap: gc_buf_cap,
      views?: true,
      consts: %{},
      const_n: 0,
      lits: %{},
      lit_n: 0,
      tco_mode: if(tco?, do: :self, else: :none),
      tail: tco?,
      loop_label: "MURO-LOOP",
      self_targets: Enum.map(param_info, fn {_n, l, _i, place, _nl} -> {place, l} end),
      scc_peers: %{},
      internal_funs: %{},
      need_gc: need_gc,
      gc_mark: "MK-M0",
      gc_hi: "MK-H0",
      scans: %{},
      dup_scans: dup_scan_keys(fun.body),
      mem_delims: MapSet.new(),
      mem_ptrs?: false,
      direct_ext: direct_ext,
      direct_out_funs: MapSet.new(),
      need_ret_ptr?: false
    }

    st = compile_fun_body(fun, ret_place, st)

    {entry_prep, st} =
      if st.need_arena do
        {k1, st} = intern_const(st, :u32, 1)
        {["SET MK-ARENA-P TO ADDRESS OF MK-ARENA", "MOVE #{k1} TO MK-ARENA-POS"], st}
      else
        {[], st}
      end

    {import_lines, st} =
      Enum.reduce(param_info, {[], st}, fn {_n, lay, i, place, nl?}, {acc, st} ->
        if nl? do
          {ls, st} = import_abi_lines("P#{i}", place, lay, st)
          {acc ++ ls, st}
        else
          {acc, st}
        end
      end)

    mark_lines =
      if need_gc do
        [
          "MOVE MK-ARENA-POS TO MK-M0",
          "MOVE MK-M0 TO MK-H0",
          "ADD #{tco_info.gc_thresh} TO MK-H0"
        ]
      else
        []
      end

    {export_lines, st} =
      if ret_needs_local? and direct_ext == nil do
        export_abi_lines("R0", "RET", fun.ret, st)
      else
        {[], st}
      end

    body_lines = Enum.reverse(st.lines) ++ export_lines ++ ["GOBACK."]

    entry_block =
      if tco? do
        prep = entry_prep ++ import_lines ++ mark_lines

        if prep == [] do
          ["    CONTINUE."]
        else
          [Enum.map_join(prep, "\n", &("    " <> &1)) <> "."]
        end ++
          ["MURO-LOOP.", Enum.map_join(body_lines, "\n", &("    " <> &1))]
      else
        all = entry_prep ++ import_lines ++ body_lines
        [Enum.map_join(all, "\n", &("    " <> &1))]
      end

    args = Enum.map(params, fn {_p, i} -> "P#{i}" end) ++ ["RET"]

    ws_items =
      const_items() ++
        pool_const_items(st.consts) ++
        pool_lit_items(st.lits) ++
        scratch_items(st.need_arena, st.arena_cap, st.gc_buf_cap, need_gc) ++
        mem_items(st) ++
        Enum.flat_map(Enum.reverse(st.locals), fn {n, lay} ->
          items_int(n, lay, 1, schema)
        end) ++
        Enum.flat_map(Enum.reverse(st.ext_locals), fn {n, lay} ->
          items_ext(n, lay, 1, schema)
        end)

    link_items =
      based_view_items(st.need_views, st.arena_cap) ++
        Enum.flat_map(params, fn {p, i} -> items_ext("P#{i}", Muro.IR.param_lay(p), 1, schema) end) ++
        items_ext("RET", fun.ret, 1, schema)

    text =
      ([
         "IDENTIFICATION DIVISION.",
         "PROGRAM-ID. #{fun.id}.",
         "DATA DIVISION.",
         "WORKING-STORAGE SECTION.",
         Enum.map_join(ws_items, "\n", & &1),
         "LINKAGE SECTION.",
         Enum.map_join(link_items, "\n", & &1),
         "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(args, " ")}.",
         "MURO-ENTRY."
       ] ++
         entry_block ++
         trap_paragraphs() ++
         ["END PROGRAM #{fun.id}.", ""])
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> Kernel.<>("\n")

    {text, st.need_bit}
  end

  # -- packed non-recursive / TCO / mutual-TCO component -------------------

  defp emit_packed_component(comp, known, classes, schema, entry_map, outside_called) do
    host = pick_host(comp, MapSet.new(comp, & &1.name))
    indexed = Enum.with_index(comp, 1)
    idx_of = Map.new(indexed, fn {f, i} -> {f.name, i} end)

    # Identify which functions use slice views and compute proven arena bounds.
    need_views = Enum.any?(comp, &fun_uses_views?(&1, schema))
    arena = analyze_arena(comp, known, classes, schema)
    need_arena = arena.need_arena
    arena_cap = arena.arena_cap
    gc_buf_cap = arena.gc_buf_cap

    # Build internal_funs metadata map for all members of `comp`.
    scc_ret_slot = fn
      {:mutual_tco, scc_id, _members} -> "S#{scc_id}-R"
      _ -> nil
    end

    internal_funs =
      Map.new(indexed, fn {f, i} ->
        cls = Map.fetch!(classes, f.name)

        {ret_slot, ret_by_ptr?, ret_ptr, perform_target} =
          case cls do
            :plain ->
              rbp? = int_lay_size(f.ret, schema) > @by_ptr_limit
              {"F#{i}-R", rbp?, if(rbp?, do: "F#{i}-RP", else: nil), "P-F#{i}"}

            :tco ->
              {"F#{i}-R", false, nil, "P-F#{i} THRU P-F#{i}-X"}

            {:mutual_tco, scc_id, _members} ->
              {"S#{scc_id}-R", false, nil, "P-F#{i} THRU S-#{scc_id}-X"}
          end

        param_slots =
          f.params
          |> Enum.with_index(1)
          |> Enum.map(fn {p, pi} ->
            lay = Muro.IR.param_lay(p)
            bp? = cls == :plain and int_lay_size(lay, schema) > @by_ptr_limit

            %{
              slot: "F#{i}-A#{pi}",
              lay: lay,
              by_ptr: bp?,
              ptr: if(bp?, do: "F#{i}-A#{pi}P", else: nil)
            }
          end)

        info = %{
          idx: i,
          fun: f,
          class: cls,
          ret_slot: ret_slot,
          ret_by_ptr: ret_by_ptr?,
          ret_ptr: ret_ptr,
          perform: perform_target,
          param_slots: param_slots
        }

        {f.name, info}
      end)

    # Shared state across all functions in the host PROGRAM-ID.
    # Allocate frame params and return slots for all members, plus shared SCC return/mark slots.
    scc_groups =
      comp
      |> Enum.reduce(%{}, fn f, acc ->
        case Map.fetch!(classes, f.name) do
          {:mutual_tco, scc_id, members} -> Map.put_new(acc, scc_id, {members, f.ret})
          _ -> acc
        end
      end)

    {base_locals, based_link_items, ptr_items, entry_buf_locals} =
      Enum.reduce(indexed, {[], [], [], []}, fn {f, i}, {locs, blinks, ptrs, ebufs} ->
        info = Map.fetch!(internal_funs, f.name)

        exported_entry? =
          f.name == host.name or Map.get(f, :export, true) or
            MapSet.member?(outside_called, f.name)

        {locs, blinks, ptrs, ebufs} =
          info.param_slots
          |> Enum.with_index(1)
          |> Enum.reduce({locs, blinks, ptrs, ebufs}, fn {ps, pi}, {ls, bs, pts, ebs} ->
            if ps.by_ptr do
              eb = if exported_entry?, do: [{"E#{i}-B#{pi}", ps.lay} | ebs], else: ebs

              {ls, bs ++ items_int_based(ps.slot, ps.lay, schema),
               ["01 #{ps.ptr} USAGE POINTER." | pts], eb}
            else
              {[{ps.slot, ps.lay} | ls], bs, pts, ebs}
            end
          end)

        case info.class do
          {:mutual_tco, _, _} ->
            {locs, blinks, ptrs, ebufs}

          _ ->
            if info.ret_by_ptr do
              eb = if exported_entry?, do: [{"E#{i}-RB", f.ret} | ebufs], else: ebufs

              {locs, blinks ++ items_int_based(info.ret_slot, f.ret, schema),
               ["01 #{info.ret_ptr} USAGE POINTER." | ptrs], eb}
            else
              {[{info.ret_slot, f.ret} | locs], blinks, ptrs, ebufs}
            end
        end
      end)

    base_locals =
      Enum.reverse(base_locals) ++
        Enum.reverse(entry_buf_locals) ++
        Enum.map(scc_groups, fn {scc_id, {_m, ret}} -> {"S#{scc_id}-R", ret} end)

    all_place_decls =
      base_locals ++
        Enum.flat_map(indexed, fn {f, _i} ->
          info = Map.fetch!(internal_funs, f.name)
          ps = for s <- info.param_slots, s.by_ptr, do: {s.slot, s.lay}
          rs = if info.ret_by_ptr, do: [{info.ret_slot, f.ret}], else: []
          ps ++ rs
        end)

    base_places =
      Enum.reduce(all_place_decls, %{}, fn {n, lay}, acc ->
        index_places(n, lay, schema, acc)
      end)

    # Mark and high-water threshold variables for allocating TCO / mutual-TCO loops.
    tco_marks =
      if need_arena do
        tco_m =
          for {f, i} <- indexed,
              Map.fetch!(classes, f.name) == :tco,
              Map.fetch!(arena.tco_info, f.name).need_gc,
              do: ["F#{i}-M", "F#{i}-HI"]

        scc_m =
          for {scc_id, {members, _ret}} <- scc_groups,
              Map.fetch!(arena.tco_info, hd(members)).need_gc,
              do: ["S#{scc_id}-M", "S#{scc_id}-HI"]

        List.flatten(tco_m ++ scc_m)
      else
        []
      end

    shared = %{
      locals: Enum.reverse(base_locals),
      ext_locals: [],
      places: base_places,
      consts: %{},
      const_n: 0,
      lits: %{},
      lit_n: 0,
      need_bit: false,
      need_views: need_views,
      need_arena: need_arena,
      arena_cap: arena_cap,
      gc_buf_cap: gc_buf_cap,
      mem_delims: MapSet.new(),
      mem_ptrs?: false,
      need_ret_ptr?: false
    }

    # Build host entry (`MURO-ENTRY.`) and secondary `ENTRY` linkage slots before
    # compiling paragraphs so exported entries not called internally by another
    # member can write top-level concatenations directly into their return slot.
    others =
      Enum.filter(comp, fn g ->
        g.name != host.name and
          (Map.get(g, :export, true) or MapSet.member?(outside_called, g.name))
      end)

    # GnuCOBOL 3.1.2 keeps the linkage items of every ENTRY of a program in one
    # flat list and clears every item past the current call's argument count.
    # Linkage items declared for a secondary ENTRY after the host's items would
    # therefore be null when that ENTRY is called. Every ENTRY instead receives
    # its arguments in the same leading positional slots `S1..Sk`, one slot per
    # argument position (the return value is the last argument). Each slot is a
    # `PIC X` area large enough for every layout that any ENTRY passes at that
    # position, with one REDEFINES view per distinct layout.
    slots = packed_linkage_slots([host | others])

    entry_views = Map.new([host | others], fn g -> {g.name, slot_views(slots, g)} end)
    {call_info, internal_called} = packed_call_info(comp)

    {direct_ext_of, direct_out_funs} =
      compute_packed_direct_ext(
        comp,
        known,
        classes,
        entry_views,
        internal_funs,
        outside_called,
        call_info,
        internal_called,
        schema
      )

    need_out_s? =
      Enum.any?(direct_ext_of, fn
        {_name, %{shared_out?: true, kind: :slice}} -> true
        _ -> false
      end)

    need_out_t? =
      Enum.any?(direct_ext_of, fn
        {_name, %{shared_out?: true, kind: :string}} -> true
        _ -> false
      end)

    {exit_modes, tail_goto_callees_of, need_exit_label, internal_funs, shared} =
      compute_packed_call_plan(
        comp,
        classes,
        entry_views,
        direct_ext_of,
        direct_out_funs,
        internal_funs,
        call_info,
        internal_called,
        shared,
        schema
      )

    host_info = Map.fetch!(internal_funs, host.name)

    # Compile each member function into its internal paragraph(s).
    # Keep mutual-TCO SCC members grouped together right before their `S-{id}-X. EXIT.`.
    emitted_sccs = MapSet.new()

    {para_blocks, shared, _} =
      Enum.reduce(indexed, {[], shared, emitted_sccs}, fn {f, i}, {blocks, sh, done_scc} ->
        dext = Map.get(direct_ext_of, f.name)
        emode = Map.fetch!(exit_modes, f.name)
        tg_callees = Map.get(tail_goto_callees_of, f.name, MapSet.new())
        need_x? = MapSet.member?(need_exit_label, f.name)

        case Map.fetch!(classes, f.name) do
          :plain ->
            {para, sh} =
              compile_packed_plain(
                f,
                i,
                dext,
                direct_out_funs,
                emode,
                tg_callees,
                need_x?,
                internal_funs,
                known,
                schema,
                sh
              )

            {[para | blocks], sh, done_scc}

          :tco ->
            tinfo = Map.fetch!(arena.tco_info, f.name)

            {para, sh} =
              compile_packed_tco(
                f,
                i,
                dext,
                direct_out_funs,
                emode,
                tg_callees,
                need_x?,
                tinfo,
                internal_funs,
                known,
                schema,
                sh
              )

            {[para | blocks], sh, done_scc}

          {:mutual_tco, scc_id, members} ->
            if MapSet.member?(done_scc, scc_id) do
              {blocks, sh, done_scc}
            else
              tinfo = Map.fetch!(arena.tco_info, hd(members))

              {scc_para, sh} =
                compile_packed_mutual_tco(
                  scc_id,
                  members,
                  direct_ext_of,
                  direct_out_funs,
                  tinfo,
                  idx_of,
                  internal_funs,
                  known,
                  schema,
                  sh
                )

              {[scc_para | blocks], sh, MapSet.put(done_scc, scc_id)}
            end
        end
      end)

    {host_ps, host_ret} = Map.fetch!(entry_views, host.name)

    {host_entry_lines, shared} =
      build_entry_block(
        host,
        host_info,
        host_ps,
        host_ret,
        Map.get(direct_ext_of, host.name),
        Map.fetch!(exit_modes, host.name),
        shared,
        schema
      )

    {sec_entries, shared} =
      Enum.reduce(others, {[], shared}, fn g, {eblocks, sh} ->
        g_info = Map.fetch!(internal_funs, g.name)
        eid = Map.fetch!(entry_map, g.name)
        {g_ps, g_ret} = Map.fetch!(entry_views, g.name)
        g_arity = length(g.params) + 1

        {body_ls, sh} =
          build_entry_block(
            g,
            g_info,
            g_ps,
            g_ret,
            Map.get(direct_ext_of, g.name),
            Map.fetch!(exit_modes, g.name),
            sh,
            schema
          )

        eblock =
          "ENTRY \"#{eid}\" USING BY REFERENCE #{Enum.join(slot_names(g_arity), " ")}.\n" <>
            Enum.map_join(body_ls, "\n", &("    " <> &1))

        {[eblock | eblocks], sh}
      end)

    host_args = slot_names(length(host.params) + 1)

    host_link_items =
      based_view_items(shared.need_views, shared.arena_cap) ++
        out_view_items(need_out_s?, need_out_t?) ++
        based_link_items ++
        slot_items(slots, schema)

    mark_items = Enum.map(tco_marks, &"01 #{&1} USAGE BINARY-LONG UNSIGNED.")

    ws_items =
      const_items() ++
        pool_const_items(shared.consts) ++
        pool_lit_items(shared.lits) ++
        scratch_items(shared.need_arena, shared.arena_cap, shared.gc_buf_cap, false) ++
        mem_items(shared) ++
        Enum.reverse(ptr_items) ++
        mark_items ++
        Enum.flat_map(Enum.reverse(shared.locals), fn {n, lay} ->
          items_int(n, lay, 1, schema)
        end) ++
        Enum.flat_map(Enum.reverse(shared.ext_locals), fn {n, lay} ->
          items_ext(n, lay, 1, schema)
        end)

    host_text =
      ([
         "IDENTIFICATION DIVISION.",
         "PROGRAM-ID. #{host.id}.",
         "DATA DIVISION.",
         "WORKING-STORAGE SECTION.",
         Enum.map_join(ws_items, "\n", & &1),
         "LINKAGE SECTION.",
         Enum.map_join(host_link_items, "\n", & &1),
         "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(host_args, " ")}.",
         "MURO-ENTRY.",
         Enum.map_join(host_entry_lines, "\n", &("    " <> &1))
       ] ++
         Enum.reverse(sec_entries) ++
         Enum.reverse(para_blocks) ++
         trap_paragraphs() ++
         ["END PROGRAM #{host.id}.", ""])
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> Kernel.<>("\n")

    # Emit thin wrapper PROGRAM-IDs for every secondary exported function so external callers
    # keep the exact PROGRAM-ID ABI.
    wrappers =
      Enum.map(others, fn g ->
        eid = Map.fetch!(entry_map, g.name)
        emit_wrapper_program(g, eid, schema)
      end)

    _ = scc_ret_slot
    {[host_text | wrappers], shared.need_bit}
  end

  # Leading positional linkage slots shared by every ENTRY of a packed program.
  defp packed_linkage_slots(entries) do
    arg_lays =
      Enum.map(entries, fn f ->
        Enum.map(f.params, &Muro.IR.param_lay/1) ++ [f.ret]
      end)

    width = arg_lays |> Enum.map(&length/1) |> Enum.max()

    Enum.map(1..width, fn k ->
      lays =
        arg_lays
        |> Enum.filter(&(length(&1) >= k))
        |> Enum.map(&Enum.at(&1, k - 1))
        |> Enum.uniq()

      views =
        lays
        |> Enum.with_index(1)
        |> Map.new(fn {lay, j} -> {lay, "S#{k}V#{j}"} end)

      %{k: k, lays: lays, views: views}
    end)
  end

  defp slot_names(arity), do: Enum.map(1..arity, &"S#{&1}")

  # Names of the linkage views that `fun` reads its parameters and return from.
  defp slot_views(slots, fun) do
    ps =
      fun.params
      |> Enum.with_index(1)
      |> Enum.map(fn {p, pi} ->
        Map.fetch!(Enum.at(slots, pi - 1).views, Muro.IR.param_lay(p))
      end)

    ret = Map.fetch!(Enum.at(slots, length(fun.params)).views, fun.ret)
    {ps, ret}
  end

  defp slot_items(slots, schema) do
    Enum.flat_map(slots, fn slot ->
      # The smallest layout: `cobc -debug` rejects a call whose argument is smaller
      # than the LINKAGE item it binds, and a REDEFINES view may be larger than
      # the item it redefines.
      size = slot.lays |> Enum.map(&ext_lay_size(&1, schema)) |> Enum.min()

      ["01 S#{slot.k} PIC X(#{size})."] ++
        Enum.flat_map(slot.lays, fn lay ->
          view = Map.fetch!(slot.views, lay)

          case items_ext(view, lay, 1, schema) do
            ["01 " <> rest | tail] ->
              redefined =
                if String.starts_with?(rest, view <> " USAGE ") do
                  view <>
                    " REDEFINES S#{slot.k} USAGE " <>
                    String.replace_prefix(rest, view <> " USAGE ", "")
                else
                  view <> " REDEFINES S#{slot.k}" <> String.replace_prefix(rest, view, "")
                end

              ["01 " <> redefined | tail]
          end
        end)
    end)
  end

  # Byte size of the external (ABI) representation of a layout. GnuCOBOL does
  # not insert alignment padding inside these records.
  defp ext_lay_size(lay, schema) do
    case lay do
      :slice ->
        4 + @cap

      :string ->
        8 + @cap

      {:pair, a, b} ->
        ext_lay_size(a, schema) + ext_lay_size(b, schema)

      {:opt, p} ->
        1 + ext_lay_size(p, schema)

      :bunc ->
        2 + ext_lay_size(:slice, schema)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        spec.ctors
        |> Enum.flat_map(& &1.fields)
        |> Enum.reduce(2, fn fl, acc -> acc + ext_lay_size(fl, schema) end)

      :u32 ->
        4

      l when l in [:nat, :u64, :i64] ->
        8

      _small ->
        1
    end
  end

  defp build_entry_block(fun, info, param_exts, ret_name, direct_ext, exit_mode, sh, schema) do
    {arena_init, sh} =
      if sh.need_arena do
        {k1, sh} = intern_const_shared(sh, :u32, 1)
        {["SET MK-ARENA-P TO ADDRESS OF MK-ARENA", "MOVE #{k1} TO MK-ARENA-POS"], sh}
      else
        {[], sh}
      end

    out_bind =
      case direct_ext do
        %{shared_out?: true, ext: out_ext} ->
          ["SET ADDRESS OF #{out_ext} TO ADDRESS OF #{ret_name}"]

        _ ->
          []
      end

    {import_ls, sh} =
      info.param_slots
      |> Enum.with_index(1)
      |> Enum.reduce({[], sh}, fn {ps, pi}, {acc, sh} ->
        if ps.by_ptr do
          buf = "E#{info.idx}-B#{pi}"
          {ls, sh} = import_abi_shared(Enum.at(param_exts, pi - 1), buf, ps.lay, sh, schema)
          {acc ++ ls ++ ["SET #{ps.ptr} TO ADDRESS OF #{buf}"], sh}
        else
          {ls, sh} = import_abi_shared(Enum.at(param_exts, pi - 1), ps.slot, ps.lay, sh, schema)
          {acc ++ ls, sh}
        end
      end)

    {ret_setup, export_src} =
      if info.ret_by_ptr do
        rbuf = "E#{info.idx}-RB"
        {["SET #{info.ret_ptr} TO ADDRESS OF #{rbuf}"], rbuf}
      else
        {[], info.ret_slot}
      end

    case exit_mode do
      {:goback, _export_ls} ->
        {arena_init ++ out_bind ++ import_ls ++ ret_setup ++ ["GO TO P-F#{info.idx}."], sh}

      _ ->
        perf = ["PERFORM #{info.perform}"]

        {export_ls, sh} =
          if direct_ext != nil do
            {[], sh}
          else
            export_abi_shared(export_src, ret_name, fun.ret, sh, schema)
          end

        {arena_init ++ out_bind ++ import_ls ++ ret_setup ++ perf ++ export_ls ++ ["GOBACK."], sh}
    end
  end

  defp compile_packed_plain(
         fun,
         idx,
         direct_ext,
         direct_out_funs,
         exit_mode,
         tail_goto_callees,
         need_exit_label?,
         internal_funs,
         known,
         schema,
         sh
       ) do
    info = Map.fetch!(internal_funs, fun.name)

    st =
      packed_fun_state(
        fun,
        idx,
        :none,
        nil,
        %{},
        false,
        nil,
        nil,
        direct_ext,
        direct_out_funs,
        tail_goto_callees,
        "F#{idx}-R",
        internal_funs,
        known,
        schema,
        sh
      )

    bind_lines =
      for(ps <- info.param_slots, ps.by_ptr, do: "SET ADDRESS OF #{ps.slot} TO #{ps.ptr}") ++
        if(info.ret_by_ptr, do: ["SET ADDRESS OF #{info.ret_slot} TO #{info.ret_ptr}"], else: [])

    st = emit(st, bind_lines)
    st = compile_fun_body(fun, "F#{idx}-R", st)
    lines = Enum.reverse(st.lines)

    para =
      format_packed_paragraph(
        ["P-F#{idx}."],
        idx,
        fun.ret,
        lines,
        exit_mode,
        need_exit_label?,
        false,
        st
      )

    {para, extract_shared(st)}
  end

  defp compile_packed_tco(
         fun,
         idx,
         direct_ext,
         direct_out_funs,
         exit_mode,
         tail_goto_callees,
         need_exit_label?,
         tco_info,
         internal_funs,
         known,
         schema,
         sh
       ) do
    need_gc = sh.need_arena and tco_info.need_gc
    mark = if need_gc, do: "F#{idx}-M", else: nil
    hi_var = if need_gc, do: "F#{idx}-HI", else: nil

    st =
      packed_fun_state(
        fun,
        idx,
        :self,
        "L-F#{idx}",
        %{},
        need_gc,
        mark,
        hi_var,
        direct_ext,
        direct_out_funs,
        tail_goto_callees,
        "F#{idx}-R",
        internal_funs,
        known,
        schema,
        sh
      )

    st = comp!(fun.body, "F#{idx}-R", st)
    lines = Enum.reverse(st.lines)

    head =
      if need_gc do
        [
          "P-F#{idx}.",
          "    MOVE MK-ARENA-POS TO #{mark}",
          "    MOVE #{mark} TO #{hi_var}",
          "    ADD #{tco_info.gc_thresh} TO #{hi_var}.",
          "L-F#{idx}."
        ]
      else
        ["P-F#{idx}.", "L-F#{idx}."]
      end

    para =
      format_packed_paragraph(
        head,
        idx,
        fun.ret,
        lines,
        exit_mode,
        need_exit_label?,
        true,
        st
      )

    {para, extract_shared(st)}
  end

  defp format_packed_paragraph(head, idx, ret_lay, lines, exit_mode, need_exit_label?, tco?, st) do
    format_body = fn
      [] -> ["    CONTINUE."]
      ls -> [Enum.map_join(ls, "\n", &("    " <> &1)) <> "."]
    end

    case exit_mode do
      {:goback, export_ls} when need_exit_label? ->
        exit_body = format_body.(export_ls ++ ["GOBACK"])
        Enum.join(head ++ format_body.(lines) ++ ["P-F#{idx}-X." | exit_body], "\n")

      {:goback, export_ls} ->
        Enum.join(head ++ format_body.(lines ++ export_ls ++ ["GOBACK"]), "\n")

      {:goto_ret, root_slot, root_exit} ->
        epilogue = move_lines("F#{idx}-R", root_slot, ret_lay, st) ++ ["GO TO #{root_exit}"]
        Enum.join(head ++ format_body.(lines ++ epilogue), "\n")

      :perform ->
        tail_x = if tco? or need_exit_label?, do: ["P-F#{idx}-X.", "    EXIT."], else: []
        Enum.join(head ++ format_body.(lines) ++ tail_x, "\n")
    end
  end

  defp compile_packed_mutual_tco(
         scc_id,
         members,
         direct_ext_of,
         direct_out_funs,
         tco_info,
         idx_of,
         internal_funs,
         known,
         schema,
         sh
       ) do
    need_gc = sh.need_arena and tco_info.need_gc
    mark = if need_gc, do: "S#{scc_id}-M", else: nil
    hi_var = if need_gc, do: "S#{scc_id}-HI", else: nil
    ret_slot = "S#{scc_id}-R"
    goback? = Enum.all?(members, &MapSet.member?(direct_out_funs, &1))

    scc_peers =
      Map.new(members, fn m ->
        mi = Map.fetch!(idx_of, m)
        info = Map.fetch!(internal_funs, m)
        {m, %{label: "L-F#{mi}", targets: Enum.map(info.param_slots, &{&1.slot, &1.lay})}}
      end)

    {rev_parts, sh} =
      Enum.reduce(members, {[], sh}, fn m, {acc, sh} ->
        mi = Map.fetch!(idx_of, m)
        fun = Map.fetch!(known, m)
        dext = Map.get(direct_ext_of, m)

        st =
          packed_fun_state(
            fun,
            mi,
            :mutual,
            "L-F#{mi}",
            scc_peers,
            need_gc,
            mark,
            hi_var,
            dext,
            direct_out_funs,
            MapSet.new(),
            ret_slot,
            internal_funs,
            known,
            schema,
            sh
          )

        st = comp!(fun.body, ret_slot, st)
        lines = Enum.reverse(st.lines) ++ ["GO TO S-#{scc_id}-X"]

        head =
          if need_gc do
            [
              "P-F#{mi}.",
              "    MOVE MK-ARENA-POS TO #{mark}",
              "    MOVE #{mark} TO #{hi_var}",
              "    ADD #{tco_info.gc_thresh} TO #{hi_var}.",
              "L-F#{mi}."
            ]
          else
            ["P-F#{mi}.", "L-F#{mi}."]
          end

        part = Enum.join(head ++ [Enum.map_join(lines, "\n", &("    " <> &1)) <> "."], "\n")
        {[part | acc], extract_shared(st)}
      end)

    exit_stmt = if goback?, do: "    GOBACK.", else: "    EXIT."

    full =
      (Enum.reverse(rev_parts) ++ ["S-#{scc_id}-X.", exit_stmt])
      |> Enum.join("\n")

    {full, sh}
  end

  defp packed_fun_state(
         fun,
         idx,
         tco_mode,
         loop_label,
         scc_peers,
         need_gc,
         mark,
         hi_var,
         direct_ext,
         direct_out_funs,
         tail_goto_callees,
         tail_dest,
         internal_funs,
         known,
         schema,
         sh
       ) do
    params = Enum.with_index(fun.params, 1)

    %{
      env: Map.new(params, fn {p, pi} -> {Muro.IR.param_name(p), "F#{idx}-A#{pi}"} end),
      lays: Map.new(fun.params, fn p -> {Muro.IR.param_name(p), Muro.IR.param_lay(p)} end),
      places: sh.places,
      locals: sh.locals,
      ext_locals: sh.ext_locals,
      lines: [],
      tmp: 0,
      tmp_prefix: "F#{idx}-",
      fun: fun.name,
      schema: schema,
      known: known,
      need_bit: sh.need_bit,
      need_views: sh.need_views,
      need_arena: sh.need_arena,
      arena_cap: sh.arena_cap,
      gc_buf_cap: sh.gc_buf_cap,
      views?: true,
      consts: sh.consts,
      const_n: sh.const_n,
      lits: sh.lits,
      lit_n: sh.lit_n,
      tco_mode: tco_mode,
      tail: tco_mode != :none or direct_ext != nil or MapSet.size(tail_goto_callees) > 0,
      loop_label: loop_label,
      self_targets: Enum.map(params, fn {p, pi} -> {"F#{idx}-A#{pi}", Muro.IR.param_lay(p)} end),
      scc_peers: scc_peers,
      internal_funs: internal_funs,
      need_gc: need_gc,
      gc_mark: mark,
      gc_hi: hi_var,
      scans: %{},
      dup_scans: dup_scan_keys(fun.body),
      mem_delims: Map.get(sh, :mem_delims, MapSet.new()),
      mem_ptrs?: Map.get(sh, :mem_ptrs?, false),
      direct_ext: direct_ext,
      direct_out_funs: direct_out_funs,
      tail_goto_callees: tail_goto_callees,
      tail_dest: tail_dest,
      need_ret_ptr?: Map.get(sh, :need_ret_ptr?, false)
    }
  end

  # Scan tail and non-tail internal calls for a packed component.
  # Composed `ws_trim` functions compile directly via `emit_ws_trim/3` in view
  # mode without invoking their underlying `trim-left`/`trim-right` IR body.
  defp packed_call_info(comp) do
    comp_set = MapSet.new(comp, & &1.name)

    call_info =
      Map.new(comp, fn f ->
        {t, nt} =
          if Map.get(f, :ws_trim, false) do
            {MapSet.new(), MapSet.new()}
          else
            scan_calls(f.body, true, comp_set, MapSet.new(), MapSet.new())
          end

        {f.name, {t, nt}}
      end)

    internal_called =
      Enum.reduce(comp, MapSet.new(), fn f, acc ->
        {t, nt} = Map.fetch!(call_info, f.name)

        MapSet.union(t, nt)
        |> Enum.reject(&(&1 == f.name))
        |> Enum.reduce(acc, &MapSet.put(&2, &1))
      end)

    {call_info, internal_called}
  end

  # Plan direct GO TO entry/tail transitions for packed paragraphs to avoid
  # GnuCOBOL PERFORM indirect return jumps:
  # 1. Closed `direct_out_funs` chains jump with GO TO and end in GOBACK.
  # 2. Non-internally-called entries jump with GO TO and export before GOBACK.
  # 3. Single-caller tail-only internal paragraphs jump with GO TO and return
  #    directly to their root caller's exit label.
  defp compute_packed_call_plan(
         comp,
         classes,
         entry_views,
         direct_ext_of,
         direct_out_funs,
         internal_funs,
         call_info,
         internal_called,
         sh,
         schema
       ) do
    {direct_entry_exports, sh} =
      Enum.reduce(comp, {%{}, sh}, fn f, {acc, sh} ->
        cls = Map.fetch!(classes, f.name)

        if Map.has_key?(entry_views, f.name) and not MapSet.member?(direct_out_funs, f.name) and
             not MapSet.member?(internal_called, f.name) and cls in [:plain, :tco] do
          if Map.get(direct_ext_of, f.name) != nil do
            {Map.put(acc, f.name, []), sh}
          else
            info = Map.fetch!(internal_funs, f.name)
            {_ps, ret_name} = Map.fetch!(entry_views, f.name)
            export_src = if info.ret_by_ptr, do: "E#{info.idx}-RB", else: info.ret_slot
            {exp_ls, sh} = export_abi_shared(export_src, ret_name, f.ret, sh, schema)
            {Map.put(acc, f.name, exp_ls), sh}
          end
        else
          {acc, sh}
        end
      end)

    tail_goto_parent =
      Enum.reduce(comp, %{}, fn g, acc ->
        g_cls = Map.fetch!(classes, g.name)
        g_info = Map.fetch!(internal_funs, g.name)

        if Map.get(direct_ext_of, g.name) == nil and
             not Map.has_key?(entry_views, g.name) and
             g_cls in [:plain, :tco] and
             not Map.get(g, :ws_trim, false) and
             not g_info.ret_by_ptr do
          any_nontail? =
            Enum.any?(comp, fn u ->
              u.name != g.name and
                MapSet.member?(elem(Map.fetch!(call_info, u.name), 1), g.name)
            end)

          tail_callers =
            for u <- comp,
                u.name != g.name,
                MapSet.member?(elem(Map.fetch!(call_info, u.name), 0), g.name),
                do: u.name

          case {any_nontail?, tail_callers} do
            {false, [caller]} ->
              c_cls = Map.fetch!(classes, caller)
              c_info = Map.fetch!(internal_funs, caller)

              # A caller with `direct_ext` exports inline at each leaf and has no
              # exit-label export epilogue, so jumping straight to P-F<caller>-X
              # from a helper would skip `export_abi_lines`.
              if c_cls in [:plain, :tco] and Map.get(direct_ext_of, caller) == nil and
                   not c_info.ret_by_ptr do
                Map.put(acc, g.name, caller)
              else
                acc
              end

            _ ->
              acc
          end
        else
          acc
        end
      end)

    tail_goto_callees_of =
      Enum.reduce(tail_goto_parent, %{}, fn {callee, caller}, acc ->
        Map.update(acc, caller, MapSet.new([callee]), &MapSet.put(&1, callee))
      end)

    {goto_ret_info, need_exit_label} =
      Enum.reduce(tail_goto_parent, {%{}, MapSet.new()}, fn {g, _caller}, {gacc, nacc} ->
        root = resolve_goto_root(g, tail_goto_parent)
        root_info = Map.fetch!(internal_funs, root)
        {Map.put(gacc, g, {root_info.ret_slot, "P-F#{root_info.idx}-X"}), MapSet.put(nacc, root)}
      end)

    exit_modes =
      Map.new(comp, fn f ->
        mode =
          cond do
            MapSet.member?(direct_out_funs, f.name) ->
              {:goback, []}

            Map.has_key?(direct_entry_exports, f.name) ->
              {:goback, Map.fetch!(direct_entry_exports, f.name)}

            Map.has_key?(goto_ret_info, f.name) ->
              {root_slot, root_exit} = Map.fetch!(goto_ret_info, f.name)
              {:goto_ret, root_slot, root_exit}

            true ->
              :perform
          end

        {f.name, mode}
      end)

    internal_funs =
      Map.new(internal_funs, fn {name, info} ->
        if info.class == :plain and MapSet.member?(need_exit_label, name) and
             Map.fetch!(exit_modes, name) == :perform do
          {name, %{info | perform: "P-F#{info.idx} THRU P-F#{info.idx}-X"}}
        else
          {name, info}
        end
      end)

    {exit_modes, tail_goto_callees_of, need_exit_label, internal_funs, sh}
  end

  defp resolve_goto_root(name, parents) do
    case Map.get(parents, name) do
      nil -> name
      parent -> resolve_goto_root(parent, parents)
    end
  end

  # Compute direct external-buffer export specs for a packed component.
  # A closed tail-call subcomponent returning `:slice` or `:string` (where no
  # member is called in non-tail position or from outside the subcomponent) can
  # write directly into the caller's external buffer through a BASED record
  # (`MK-OUT-S` / `MK-OUT-T`), eliminating intermediate copies across helpers.
  defp compute_packed_direct_ext(
         comp,
         known,
         classes,
         entry_views,
         internal_funs,
         outside_called,
         call_info,
         internal_called,
         schema
       ) do
    {dext_map, shared_set} =
      Enum.reduce([:slice, :string], {%{}, MapSet.new()}, fn kind, {dacc, sacc} ->
        out_name = if kind == :slice, do: "MK-OUT-S", else: "MK-OUT-T"

        init_set =
          comp
          |> Enum.filter(fn f ->
            f.ret == kind and not Map.get(f, :ws_trim, false) and
              not MapSet.member?(outside_called, f.name)
          end)
          |> MapSet.new(& &1.name)

        closed = prune_direct_out_set(init_set, comp, call_info)

        # Undirected connected components over tail calls within `closed`.
        undir =
          Enum.reduce(closed, %{}, fn u, acc ->
            {t, _nt} = Map.fetch!(call_info, u)

            t
            |> Enum.filter(&(MapSet.member?(closed, &1) and &1 != u))
            |> Enum.reduce(acc, fn v, a ->
              a
              |> Map.update(u, MapSet.new([v]), &MapSet.put(&1, v))
              |> Map.update(v, MapSet.new([u]), &MapSet.put(&1, u))
            end)
          end)

        {subs, _vis} =
          Enum.reduce(closed, {[], MapSet.new()}, fn u, {acc, vis} ->
            if MapSet.member?(vis, u) do
              {acc, vis}
            else
              {members, vis} = bfs_undirected([u], vis, undir, [])
              {[members | acc], vis}
            end
          end)

        Enum.reduce(subs, {dacc, sacc}, fn sub, {da, sa} ->
          has_cat? = Enum.any?(sub, &has_tail_cat?(Map.fetch!(known, &1).body))
          has_entry? = Enum.any?(sub, &Map.has_key?(entry_views, &1))

          cond do
            not has_cat? or not has_entry? ->
              {da, sa}

            length(sub) == 1 ->
              [only] = sub
              fun = Map.fetch!(known, only)
              cls = Map.fetch!(classes, only)

              if cls in [:plain, :tco] do
                {_ps, ret_name} = Map.fetch!(entry_views, only)
                info = Map.fetch!(internal_funs, only)
                spec = direct_ext_spec(fun, ret_name, info.ret_slot, schema)
                if spec, do: {Map.put(da, only, spec), sa}, else: {da, sa}
              else
                {da, sa}
              end

            true ->
              entry_has_views? =
                Enum.any?(sub, fn m ->
                  Map.has_key?(entry_views, m) and
                    Enum.any?(
                      Map.fetch!(known, m).params,
                      &has_view_lay?(Muro.IR.param_lay(&1), schema)
                    )
                end)

              Enum.reduce(sub, {da, sa}, fn m, {d2, s2} ->
                fun = Map.fetch!(known, m)
                info = Map.fetch!(internal_funs, m)

                m_has_views? =
                  Enum.any?(fun.params, &has_view_lay?(Muro.IR.param_lay(&1), schema))

                spec = %{
                  ext: out_name,
                  view_dest: info.ret_slot,
                  kind: kind,
                  has_slice_params?: entry_has_views? and m_has_views?,
                  shared_out?: true
                }

                {Map.put(d2, m, spec), MapSet.put(s2, m)}
              end)
          end
        end)
      end)

    # Preserve single-function direct export for outside-called entries that are
    # not called internally and do not touch shared MK-OUT-S / MK-OUT-T.
    dext_map =
      Enum.reduce(comp, dext_map, fn f, acc ->
        cls = Map.fetch!(classes, f.name)

        if not Map.has_key?(acc, f.name) and cls in [:plain, :tco] and
             not MapSet.member?(internal_called, f.name) and Map.has_key?(entry_views, f.name) do
          {_ps, ret_name} = Map.fetch!(entry_views, f.name)
          info = Map.fetch!(internal_funs, f.name)

          case direct_ext_spec(f, ret_name, info.ret_slot, schema) do
            nil -> acc
            spec -> Map.put(acc, f.name, spec)
          end
        else
          acc
        end
      end)

    {dext_map, shared_set}
  end

  defp prune_direct_out_set(d_set, comp, call_info) do
    bad =
      Enum.reduce(comp, MapSet.new(), fn caller, acc ->
        {t, nt} = Map.fetch!(call_info, caller.name)
        acc = Enum.reduce(nt, acc, &MapSet.put(&2, &1))

        if MapSet.member?(d_set, caller.name) do
          acc
        else
          Enum.reduce(t, acc, &MapSet.put(&2, &1))
        end
      end)

    next = MapSet.difference(d_set, bad)

    if MapSet.size(next) == MapSet.size(d_set),
      do: next,
      else: prune_direct_out_set(next, comp, call_info)
  end

  defp direct_ext_spec(fun, ext_ret, view_dest, schema) do
    if fun.ret in [:slice, :string] and not Map.get(fun, :ws_trim, false) and
         has_tail_cat?(fun.body) do
      has_slice_params? =
        Enum.any?(fun.params, &has_view_lay?(Muro.IR.param_lay(&1), schema))

      %{
        ext: ext_ret,
        view_dest: view_dest,
        kind: fun.ret,
        has_slice_params?: has_slice_params?,
        shared_out?: false
      }
    else
      nil
    end
  end

  defp has_tail_cat?({:bcat, _, _} = tm), do: length(flatten_cat(tm, :slice)) >= 2
  defp has_tail_cat?({:scat, _, _} = tm), do: length(flatten_cat(tm, :string)) >= 2
  defp has_tail_cat?({:let, _, _, _, _, body}), do: has_tail_cat?(body)
  defp has_tail_cat?({:letp, _, _, _, body}), do: has_tail_cat?(body)

  defp has_tail_cat?({:match, {:wrd, _, :none, []}, arms}) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == "wnone" end) do
      {:arm, _, _, body} -> has_tail_cat?(body)
      nil -> false
    end
  end

  defp has_tail_cat?({:match, _, arms}),
    do: Enum.any?(arms, fn {:arm, _, _, body} -> has_tail_cat?(body) end)

  defp has_tail_cat?(_), do: false

  defp compile_fun_body(fun, dest, st) do
    if Map.get(fun, :ws_trim, false) and Map.get(st, :views?, false) do
      case fun.params do
        [p] ->
          src = Map.fetch!(st.env, Muro.IR.param_name(p))
          emit_ws_trim(src, dest, st)

        _ ->
          comp!(fun.body, dest, st)
      end
    else
      comp!(fun.body, dest, st)
    end
  end

  defp extract_shared(st) do
    %{
      locals: st.locals,
      ext_locals: st.ext_locals,
      places: st.places,
      consts: st.consts,
      const_n: st.const_n,
      lits: st.lits,
      lit_n: st.lit_n,
      need_bit: st.need_bit,
      need_views: st.need_views,
      need_arena: st.need_arena,
      arena_cap: st.arena_cap,
      gc_buf_cap: st.gc_buf_cap,
      mem_delims: Map.get(st, :mem_delims, MapSet.new()),
      mem_ptrs?: Map.get(st, :mem_ptrs?, false),
      need_ret_ptr?: Map.get(st, :need_ret_ptr?, false)
    }
  end

  defp emit_wrapper_program(fun, entry_id, schema) do
    params = Enum.with_index(fun.params, 1)
    args = Enum.map(params, fn {_p, i} -> "P#{i}" end) ++ ["RET"]

    link_items =
      Enum.flat_map(params, fn {p, i} -> items_ext("P#{i}", Muro.IR.param_lay(p), 1, schema) end) ++
        items_ext("RET", fun.ret, 1, schema)

    [
      "IDENTIFICATION DIVISION.",
      "PROGRAM-ID. #{fun.id}.",
      "DATA DIVISION.",
      "LINKAGE SECTION.",
      Enum.map_join(link_items, "\n", & &1),
      "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(args, " ")}.",
      "MURO-ENTRY.",
      "    CALL \"#{entry_id}\" USING BY REFERENCE #{Enum.join(args, " ")}",
      "    GOBACK.",
      "END PROGRAM #{fun.id}.",
      ""
    ]
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  # -- truly recursive PROGRAM-ID (IS RECURSIVE + LOCAL-STORAGE) -----------

  defp emit_recursive_fun(fun, known, schema) do
    params = Enum.with_index(fun.params, 1)

    places =
      Enum.reduce(params, %{"RET" => fun.ret}, fn {p, i}, acc ->
        index_places("P#{i}", Muro.IR.param_lay(p), schema, acc)
      end)
      |> then(&index_places("RET", fun.ret, schema, &1))

    st = %{
      env: Map.new(params, fn {p, i} -> {Muro.IR.param_name(p), "P#{i}"} end),
      lays: Map.new(fun.params, fn p -> {Muro.IR.param_name(p), Muro.IR.param_lay(p)} end),
      places: places,
      locals: [],
      ext_locals: [],
      lines: [],
      tmp: 0,
      tmp_prefix: "",
      fun: fun.name,
      schema: schema,
      known: known,
      need_bit: false,
      need_views: false,
      need_arena: false,
      arena_cap: 0,
      gc_buf_cap: 0,
      views?: false,
      consts: %{},
      const_n: 0,
      lits: %{},
      lit_n: 0,
      tco_mode: :none,
      tail: false,
      loop_label: nil,
      self_targets: [],
      scc_peers: %{},
      internal_funs: %{},
      need_gc: false,
      gc_mark: nil,
      gc_hi: nil,
      scans: %{},
      dup_scans: dup_scan_keys(fun.body),
      mem_delims: MapSet.new(),
      mem_ptrs?: false,
      direct_ext: nil,
      direct_out_funs: MapSet.new()
    }

    st = comp!(fun.body, "RET", st)
    args = Enum.map(params, fn {_p, i} -> "P#{i}" end) ++ ["RET"]

    ws_items = const_items() ++ pool_const_items(st.consts) ++ pool_lit_items(st.lits)

    local_items =
      scratch_items(false, 0, 0, false) ++
        Enum.flat_map(Enum.reverse(st.locals), fn {n, lay} ->
          items_ext(n, lay, 1, schema)
        end)

    link_items =
      Enum.flat_map(params, fn {p, i} -> items_ext("P#{i}", Muro.IR.param_lay(p), 1, schema) end) ++
        items_ext("RET", fun.ret, 1, schema)

    body = Enum.reverse(st.lines) ++ ["GOBACK."]

    text =
      ([
         "IDENTIFICATION DIVISION.",
         "PROGRAM-ID. #{fun.id} IS RECURSIVE.",
         "DATA DIVISION.",
         "WORKING-STORAGE SECTION.",
         Enum.map_join(ws_items, "\n", & &1),
         "LOCAL-STORAGE SECTION.",
         Enum.map_join(local_items, "\n", & &1),
         "LINKAGE SECTION.",
         Enum.map_join(link_items, "\n", & &1),
         "PROCEDURE DIVISION USING BY REFERENCE #{Enum.join(args, " ")}.",
         "MURO-ENTRY.",
         Enum.map_join(body, "\n", &("    " <> &1))
       ] ++
         trap_paragraphs() ++
         ["END PROGRAM #{fun.id}.", ""])
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> Kernel.<>("\n")

    {text, st.need_bit}
  end

  defp trap_paragraphs do
    [
      "MURO-TRAP.",
      "    DISPLAY \"cobol: slice capacity\" UPON SYSERR",
      "    STOP RUN RETURNING 1.",
      "MURO-NAT-TRAP.",
      "    DISPLAY \"cobol: nat overflow\" UPON SYSERR",
      "    STOP RUN RETURNING 1."
    ]
  end

  # -- storage items and pools ---------------------------------------------

  defp const_items do
    [
      "01 MK-HALF USAGE BINARY-DOUBLE UNSIGNED VALUE #{@half}.",
      "01 MK-Z USAGE BINARY-DOUBLE SIGNED VALUE -#{@half}.",
      "01 MK-I64MAX USAGE BINARY-DOUBLE SIGNED VALUE #{@i64max}.",
      "01 MK-U64MAX USAGE BINARY-DOUBLE UNSIGNED VALUE #{@u64max}."
    ]
  end

  defp scratch_items(need_arena?, arena_cap, gc_buf_cap, need_standalone_mark?) do
    base = [
      "01 MK-CELL.",
      "   03 MK-N USAGE BINARY-CHAR UNSIGNED.",
      "   03 MK-X REDEFINES MK-N PIC X.",
      "01 MK-U USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-U-R REDEFINES MK-U.",
      "   03 MK-U-LO USAGE BINARY-LONG UNSIGNED.",
      "   03 MK-U-HI USAGE BINARY-LONG UNSIGNED.",
      "01 MK-V USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-T USAGE BINARY-DOUBLE UNSIGNED.",
      "01 MK-S USAGE BINARY-DOUBLE SIGNED.",
      "01 MK-S2 USAGE BINARY-DOUBLE SIGNED.",
      "01 MK-I USAGE BINARY-LONG UNSIGNED.",
      "01 MK-J USAGE BINARY-LONG UNSIGNED.",
      "01 MK-E USAGE BINARY-LONG UNSIGNED.",
      "01 MK-C USAGE BINARY-LONG UNSIGNED.",
      "01 MK-Q USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-W USAGE BINARY-CHAR UNSIGNED.",
      "01 MK-F USAGE BINARY-CHAR UNSIGNED."
    ]

    mark =
      if need_standalone_mark? do
        [
          "01 MK-M0 USAGE BINARY-LONG UNSIGNED.",
          "01 MK-H0 USAGE BINARY-LONG UNSIGNED."
        ]
      else
        []
      end

    arena =
      if need_arena? do
        [
          "01 MK-ARENA-P USAGE POINTER.",
          "01 MK-ARENA-PR REDEFINES MK-ARENA-P PIC X(8).",
          "01 MK-ARENA-POS USAGE BINARY-LONG UNSIGNED VALUE 1.",
          "01 MK-GC-DST USAGE BINARY-LONG UNSIGNED.",
          "01 MK-GC-LEN USAGE BINARY-LONG UNSIGNED.",
          "01 MK-ARENA PIC X(#{arena_cap})."
        ] ++
          if(gc_buf_cap > 0, do: ["01 MK-GC-BUF PIC X(#{gc_buf_cap})."], else: [])
      else
        []
      end

    base ++ mark ++ arena
  end

  # Pointer difference is the low 32 bits. A slice is at most 4096 octets,
  # so the two addresses sit in the same 4GB-aligned region on the hosts
  # this image runs on, and the low half is the byte offset.
  defp mem_items(st) do
    ptrs =
      if Map.get(st, :mem_ptrs?, false) do
        [
          "01 MK-MP USAGE POINTER.",
          "01 MK-MP-R REDEFINES MK-MP.",
          "   03 MK-MP-LO USAGE BINARY-LONG UNSIGNED.",
          "   03 MK-MP-HI USAGE BINARY-LONG UNSIGNED.",
          "01 MK-MQ USAGE POINTER.",
          "01 MK-MQ-R REDEFINES MK-MQ.",
          "   03 MK-MQ-LO USAGE BINARY-LONG UNSIGNED.",
          "   03 MK-MQ-HI USAGE BINARY-LONG UNSIGNED."
        ]
      else
        []
      end

    ret_ptr =
      if Map.get(st, :need_ret_ptr?, false) do
        [
          "01 MK-RET-P USAGE POINTER.",
          "01 MK-RET-PR REDEFINES MK-RET-P PIC X(8).",
          "01 MK-OUT-TMP PIC X(#{@cap})."
        ]
      else
        []
      end

    delims =
      st
      |> Map.get(:mem_delims, MapSet.new())
      |> Enum.sort()
      |> Enum.map(fn n ->
        "01 MK-D-#{n} USAGE BINARY-LONG UNSIGNED VALUE #{n}."
      end)

    ptrs ++ ret_ptr ++ delims
  end

  defp based_view_items(false, _cap), do: []

  defp based_view_items(true, arena_cap) do
    sz = max(@cap, arena_cap)

    [
      "01 MK-VA PIC X(#{sz}) BASED.",
      "01 MK-VB PIC X(#{sz}) BASED."
    ]
  end

  defp out_view_items(need_out_s?, need_out_t?) do
    s =
      if need_out_s? do
        [
          "01 MK-OUT-S BASED.",
          "   03 MK-OUT-S-L USAGE BINARY-LONG UNSIGNED.",
          "   03 MK-OUT-S-B PIC X(#{@cap})."
        ]
      else
        []
      end

    t =
      if need_out_t? do
        [
          "01 MK-OUT-T BASED.",
          "   03 MK-OUT-T-L USAGE BINARY-LONG UNSIGNED.",
          "   03 MK-OUT-T-C USAGE BINARY-LONG UNSIGNED.",
          "   03 MK-OUT-T-B PIC X(#{@cap})."
        ]
      else
        []
      end

    s ++ t
  end

  defp pool_const_items(consts) do
    consts
    |> Enum.sort_by(fn {_k, {idx, _name}} -> idx end)
    |> Enum.map(fn {{kind, val}, {_idx, name}} ->
      "01 #{name} USAGE #{const_usage(kind)} VALUE #{val}."
    end)
  end

  defp const_usage(:u8), do: "BINARY-CHAR UNSIGNED"
  defp const_usage(:u16), do: "BINARY-SHORT UNSIGNED"
  defp const_usage(:u32), do: "BINARY-LONG UNSIGNED"
  defp const_usage(:u64), do: "BINARY-DOUBLE UNSIGNED"
  defp const_usage(:i64), do: "BINARY-DOUBLE SIGNED"

  defp pool_lit_items(lits) do
    lits
    |> Enum.sort_by(fn {_bin, {idx, _name}} -> idx end)
    |> Enum.map(fn {bin, {_idx, name}} ->
      len = byte_size(bin)

      hex_parts =
        bin
        |> :binary.bin_to_list()
        |> Enum.chunk_every(32)
        |> Enum.map(fn chunk ->
          hex =
            Enum.map_join(chunk, fn b ->
              b |> Integer.to_string(16) |> String.pad_leading(2, "0")
            end)

          "X\"#{hex}\""
        end)

      case hex_parts do
        [one] -> "01 #{name} PIC X(#{len}) VALUE #{one}."
        many -> "01 #{name} PIC X(#{len}) VALUE\n    #{Enum.join(many, " &\n    ")}."
      end
    end)
  end

  defp intern_const(st, kind, val) do
    key = {kind, val}

    case Map.get(st.consts, key) do
      {_idx, name} ->
        {name, st}

      nil ->
        n = st.const_n + 1
        name = "MK-K#{n}"
        {name, %{st | consts: Map.put(st.consts, key, {n, name}), const_n: n}}
    end
  end

  defp intern_const_shared(sh, kind, val) do
    key = {kind, val}

    case Map.get(sh.consts, key) do
      {_idx, name} ->
        {name, sh}

      nil ->
        n = sh.const_n + 1
        name = "MK-K#{n}"
        {name, %{sh | consts: Map.put(sh.consts, key, {n, name}), const_n: n}}
    end
  end

  defp intern_lit(st, bin) when is_binary(bin) and byte_size(bin) > 0 do
    case Map.get(st.lits, bin) do
      {_idx, name} ->
        {name, st}

      nil ->
        n = st.lit_n + 1
        name = "MK-L#{n}"
        {name, %{st | lits: Map.put(st.lits, bin, {n, name}), lit_n: n}}
    end
  end

  defp move_const(st, _kind, 0, dest), do: {["MOVE ZERO TO #{dest}"], st}

  defp move_const(st, kind, val, dest) do
    {cname, st} = intern_const(st, kind, val)
    {["MOVE #{cname} TO #{dest}"], st}
  end

  # -- external ABI <-> internal view conversion ---------------------------

  defp import_abi_lines(ext, int, lay, st) do
    case lay do
      :slice ->
        {k1, st} = intern_const(st, :u32, 1)

        {[
           "SET #{piece(int, "P")} TO ADDRESS OF #{piece(ext, "B")}",
           "MOVE #{k1} TO #{piece(int, "O")}",
           "MOVE #{piece(ext, "L")} TO #{piece(int, "L")}"
         ], %{st | need_views: true}}

      :string ->
        {k1, st} = intern_const(st, :u32, 1)

        {[
           "SET #{piece(int, "P")} TO ADDRESS OF #{piece(ext, "B")}",
           "MOVE #{k1} TO #{piece(int, "O")}",
           "MOVE #{piece(ext, "L")} TO #{piece(int, "L")}",
           "MOVE #{piece(ext, "C")} TO #{piece(int, "C")}"
         ], %{st | need_views: true}}

      {:pair, a, b} ->
        {la, st} = import_abi_lines(piece(ext, "A"), piece(int, "A"), a, st)
        {lb, st} = import_abi_lines(piece(ext, "R"), piece(int, "R"), b, st)
        {la ++ lb, st}

      {:opt, p} ->
        {lp, st} = import_abi_lines(piece(ext, "P"), piece(int, "P"), p, st)

        {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "IF #{piece(ext, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      :bunc ->
        {lp, st} = import_abi_lines(piece(ext, "P"), piece(int, "P"), {:pair, :u8, :slice}, st)

        {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "IF #{piece(ext, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      {:data, dname} ->
        spec = Map.fetch!(st.schema, dname)

        {whens, st} =
          spec.ctors
          |> Enum.with_index()
          |> Enum.reduce({[], st}, fn {c, ci}, {wacc, st} ->
            {fls, st} =
              c.fields
              |> Enum.with_index()
              |> Enum.reduce({[], st}, fn {fl, fi}, {facc, st} ->
                {ls, st} =
                  import_abi_lines(
                    piece(ext, "C#{ci}F#{fi}"),
                    piece(int, "C#{ci}F#{fi}"),
                    fl,
                    st
                  )

                {facc ++ ls, st}
              end)

            if fls == [], do: {wacc, st}, else: {wacc ++ ["WHEN #{ci}"] ++ fls, st}
          end)

        cond do
          whens == [] ->
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}"], st}

          length(spec.ctors) == 1 ->
            [_when0 | body] = whens
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}"] ++ body, st}

          true ->
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "EVALUATE #{piece(ext, "G")}"] ++
               whens ++ ["END-EVALUATE"], st}
        end

      _ ->
        {["MOVE #{ext} TO #{int}"], st}
    end
  end

  # Like import_abi_lines, but copies slice/string bytes into MK-ARENA so a
  # reusable external-ABI temp returned by a recursive CALL cannot be clobbered.
  defp import_abi_owned(ext, int, lay, st) do
    case lay do
      :slice ->
        el = piece(ext, "L")
        eb = piece(ext, "B")

        lines = [
          "MOVE #{el} TO #{piece(int, "L")}",
          "IF #{el} > 0",
          "MOVE MK-ARENA-POS TO MK-J",
          "ADD #{el} TO MK-J",
          "IF MK-J > #{st.arena_cap}",
          "PERFORM MURO-TRAP",
          "END-IF",
          "SET #{piece(int, "P")} TO MK-ARENA-P",
          "MOVE MK-ARENA-POS TO #{piece(int, "O")}",
          "MOVE #{eb}(1:#{el}) TO MK-ARENA(MK-ARENA-POS:#{el})",
          "ADD #{el} TO MK-ARENA-POS",
          "END-IF"
        ]

        {lines, %{st | need_views: true, need_arena: true}}

      :string ->
        {ls, st} = import_abi_owned(ext, int, :slice, st)
        {ls ++ ["MOVE #{piece(ext, "C")} TO #{piece(int, "C")}"], st}

      {:pair, a, b} ->
        {la, st} = import_abi_owned(piece(ext, "A"), piece(int, "A"), a, st)
        {lb, st} = import_abi_owned(piece(ext, "R"), piece(int, "R"), b, st)
        {la ++ lb, st}

      {:opt, p} ->
        {lp, st} = import_abi_owned(piece(ext, "P"), piece(int, "P"), p, st)

        {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "IF #{piece(ext, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      :bunc ->
        {lp, st} = import_abi_owned(piece(ext, "P"), piece(int, "P"), {:pair, :u8, :slice}, st)

        {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "IF #{piece(ext, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      {:data, dname} ->
        spec = Map.fetch!(st.schema, dname)

        {whens, st} =
          spec.ctors
          |> Enum.with_index()
          |> Enum.reduce({[], st}, fn {c, ci}, {wacc, st} ->
            {fls, st} =
              c.fields
              |> Enum.with_index()
              |> Enum.reduce({[], st}, fn {fl, fi}, {facc, st} ->
                {ls, st} =
                  import_abi_owned(
                    piece(ext, "C#{ci}F#{fi}"),
                    piece(int, "C#{ci}F#{fi}"),
                    fl,
                    st
                  )

                {facc ++ ls, st}
              end)

            if fls == [], do: {wacc, st}, else: {wacc ++ ["WHEN #{ci}"] ++ fls, st}
          end)

        cond do
          whens == [] ->
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}"], st}

          length(spec.ctors) == 1 ->
            [_when0 | body] = whens
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}"] ++ body, st}

          true ->
            {["MOVE #{piece(ext, "G")} TO #{piece(int, "G")}", "EVALUATE #{piece(ext, "G")}"] ++
               whens ++ ["END-EVALUATE"], st}
        end

      _ ->
        {["MOVE #{ext} TO #{int}"], st}
    end
  end

  defp export_abi_lines(int, ext, lay, st) do
    case lay do
      :slice ->
        il = piece(int, "L")
        io = piece(int, "O")
        ip = piece(int, "P")

        {[
           "MOVE #{il} TO #{piece(ext, "L")}",
           "IF #{il} > 0",
           "SET ADDRESS OF MK-VA TO #{ip}",
           "MOVE MK-VA(#{io}:#{il}) TO #{piece(ext, "B")}(1:#{il})",
           "END-IF"
         ], %{st | need_views: true}}

      :string ->
        il = piece(int, "L")
        io = piece(int, "O")
        ip = piece(int, "P")

        {[
           "MOVE #{il} TO #{piece(ext, "L")}",
           "MOVE #{piece(int, "C")} TO #{piece(ext, "C")}",
           "IF #{il} > 0",
           "SET ADDRESS OF MK-VA TO #{ip}",
           "MOVE MK-VA(#{io}:#{il}) TO #{piece(ext, "B")}(1:#{il})",
           "END-IF"
         ], %{st | need_views: true}}

      {:pair, a, b} ->
        {la, st} = export_abi_lines(piece(int, "A"), piece(ext, "A"), a, st)
        {lb, st} = export_abi_lines(piece(int, "R"), piece(ext, "R"), b, st)
        {la ++ lb, st}

      {:opt, p} ->
        {lp, st} = export_abi_lines(piece(int, "P"), piece(ext, "P"), p, st)

        {["MOVE #{piece(int, "G")} TO #{piece(ext, "G")}", "IF #{piece(int, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      :bunc ->
        {lp, st} = export_abi_lines(piece(int, "P"), piece(ext, "P"), {:pair, :u8, :slice}, st)

        {["MOVE #{piece(int, "G")} TO #{piece(ext, "G")}", "IF #{piece(int, "G")} = 1"] ++
           lp ++ ["END-IF"], st}

      {:data, dname} ->
        spec = Map.fetch!(st.schema, dname)

        {whens, st} =
          spec.ctors
          |> Enum.with_index()
          |> Enum.reduce({[], st}, fn {c, ci}, {wacc, st} ->
            {fls, st} =
              c.fields
              |> Enum.with_index()
              |> Enum.reduce({[], st}, fn {fl, fi}, {facc, st} ->
                {ls, st} =
                  export_abi_lines(
                    piece(int, "C#{ci}F#{fi}"),
                    piece(ext, "C#{ci}F#{fi}"),
                    fl,
                    st
                  )

                {facc ++ ls, st}
              end)

            if fls == [], do: {wacc, st}, else: {wacc ++ ["WHEN #{ci}"] ++ fls, st}
          end)

        cond do
          whens == [] ->
            {["MOVE #{piece(int, "G")} TO #{piece(ext, "G")}"], st}

          length(spec.ctors) == 1 ->
            [_when0 | body] = whens
            {["MOVE #{piece(int, "G")} TO #{piece(ext, "G")}"] ++ body, st}

          true ->
            {["MOVE #{piece(int, "G")} TO #{piece(ext, "G")}", "EVALUATE #{piece(int, "G")}"] ++
               whens ++ ["END-EVALUATE"], st}
        end

      _ ->
        {["MOVE #{int} TO #{ext}"], st}
    end
  end

  defp needs_abi_conv?(lay) when lay in [:nat, :u8, :u32, :u64, :i64, :wbool, :unit], do: false
  defp needs_abi_conv?(_), do: true

  defp import_abi_shared(ext, int, lay, sh, schema) do
    fake = %{consts: sh.consts, const_n: sh.const_n, need_views: sh.need_views, schema: schema}
    {ls, fake} = import_abi_lines(ext, int, lay, fake)
    {ls, %{sh | consts: fake.consts, const_n: fake.const_n, need_views: fake.need_views}}
  end

  defp export_abi_shared(int, ext, lay, sh, schema) do
    fake = %{consts: sh.consts, const_n: sh.const_n, need_views: sh.need_views, schema: schema}
    {ls, fake} = export_abi_lines(int, ext, lay, fake)
    {ls, %{sh | consts: fake.consts, const_n: fake.const_n, need_views: fake.need_views}}
  end

  # -- arena compaction and static bounds analysis for TCO loops -----------

  defp gc_compact_lines(targets, st) do
    mark = st.gc_mark
    hi_var = st.gc_hi

    reloc_lines =
      Enum.flat_map(targets, fn {place, lay} ->
        gc_reloc_place(place, lay, mark, st.gc_buf_cap, st.schema)
      end)

    if reloc_lines == [] do
      [
        "IF MK-ARENA-POS > #{hi_var}",
        "MOVE #{mark} TO MK-ARENA-POS",
        "END-IF"
      ]
    else
      [
        "IF MK-ARENA-POS > #{hi_var}",
        "MOVE 1 TO MK-GC-DST"
      ] ++
        reloc_lines ++
        [
          "MOVE MK-GC-DST TO MK-GC-LEN",
          "SUBTRACT 1 FROM MK-GC-LEN",
          "IF MK-GC-LEN > 0",
          "MOVE #{mark} TO MK-J",
          "ADD MK-GC-LEN TO MK-J",
          "IF MK-J > #{st.arena_cap}",
          "PERFORM MURO-TRAP",
          "END-IF",
          "MOVE MK-GC-BUF(1:MK-GC-LEN) TO MK-ARENA(#{mark}:MK-GC-LEN)",
          "END-IF",
          "MOVE #{mark} TO MK-ARENA-POS",
          "ADD MK-GC-LEN TO MK-ARENA-POS",
          "END-IF"
        ]
    end
  end

  defp gc_reloc_place(place, lay, mark, gc_buf_cap, schema) do
    case lay do
      l when l in [:slice, :string] ->
        pl = piece(place, "L")
        po = piece(place, "O")
        pr = piece(place, "PR")

        [
          "IF #{pl} > 0 AND #{pr} = MK-ARENA-PR AND #{po} >= #{mark}",
          "MOVE MK-GC-DST TO MK-J",
          "ADD #{pl} TO MK-J",
          "IF MK-J > #{gc_buf_cap}",
          "PERFORM MURO-TRAP",
          "END-IF",
          "MOVE MK-ARENA(#{po}:#{pl}) TO MK-GC-BUF(MK-GC-DST:#{pl})",
          "MOVE MK-GC-DST TO MK-J",
          "SUBTRACT 1 FROM MK-J",
          "ADD #{mark} TO MK-J",
          "MOVE MK-J TO #{po}",
          "ADD #{pl} TO MK-GC-DST",
          "END-IF"
        ]

      {:pair, a, b} ->
        gc_reloc_place(piece(place, "A"), a, mark, gc_buf_cap, schema) ++
          gc_reloc_place(piece(place, "R"), b, mark, gc_buf_cap, schema)

      {:opt, p} ->
        inner = gc_reloc_place(piece(place, "P"), p, mark, gc_buf_cap, schema)
        if inner == [], do: [], else: ["IF #{piece(place, "G")} = 1"] ++ inner ++ ["END-IF"]

      :bunc ->
        inner = gc_reloc_place(piece(place, "P"), {:pair, :u8, :slice}, mark, gc_buf_cap, schema)
        if inner == [], do: [], else: ["IF #{piece(place, "G")} = 1"] ++ inner ++ ["END-IF"]

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        whens =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            ls =
              c.fields
              |> Enum.with_index()
              |> Enum.flat_map(fn {fl, fi} ->
                gc_reloc_place(piece(place, "C#{ci}F#{fi}"), fl, mark, gc_buf_cap, schema)
              end)

            if ls == [], do: [], else: ["WHEN #{ci}"] ++ ls
          end)

        cond do
          whens == [] -> []
          length(spec.ctors) == 1 -> tl(whens)
          true -> ["EVALUATE #{piece(place, "G")}"] ++ whens ++ ["END-EVALUATE"]
        end

      _ ->
        []
    end
  end

  defp analyze_arena(comp, known, classes, schema) do
    comp_names = Enum.map(comp, & &1.name)
    comp_set = MapSet.new(comp_names)

    adj =
      Map.new(comp, fn f ->
        callees =
          f.body
          |> collect_callees(MapSet.new())
          |> Enum.filter(&MapSet.member?(comp_set, &1))

        {f.name, callees}
      end)

    # tarjan_sccs returns SCCs in bottom-up (callee-before-caller) order.
    sccs = tarjan_sccs(comp_names, adj)

    {bounds, tco_info} =
      Enum.reduce(sccs, {%{}, %{}}, fn members, {bacc, tacc} ->
        cls = Map.fetch!(classes, hd(members))

        case cls do
          :plain ->
            [name] = members
            fun = Map.fetch!(known, name)

            {ex, pk} =
              term_arena_bounds(fun.body, false, MapSet.new(), bacc, comp_set, known, schema)

            info = %{need_gc: false, gc_thresh: 0, live_bytes: 0}
            {Map.put(bacc, name, {ex, pk}), Map.put(tacc, name, info)}

          _ ->
            member_set = MapSet.new(members)

            {step_exit, step_peak, live_bytes, loop_alloc?} =
              Enum.reduce(members, {0, 0, 0, false}, fn m, {se, sp, lb, la} ->
                fun = Map.fetch!(known, m)

                {ex, pk} =
                  term_arena_bounds(fun.body, true, member_set, bacc, comp_set, known, schema)

                {_rt, mla} =
                  term_loop_alloc(fun.body, true, member_set, bacc, comp_set, known, schema)

                mlive = count_slice_leaves_params(fun.params, schema) * @cap
                {max(se, ex), max(sp, pk), max(lb, mlive), la or mla}
              end)

            need_gc = loop_alloc?

            {gc_thresh, scc_exit, scc_peak} =
              if need_gc do
                thresh = min(@max_arena_cap, live_bytes + @gc_slack)
                {thresh, cap_bytes(thresh + step_exit), cap_bytes(thresh + step_peak)}
              else
                {0, step_exit, step_peak}
              end

            info = %{need_gc: need_gc, gc_thresh: gc_thresh, live_bytes: live_bytes}

            bacc2 = Enum.reduce(members, bacc, &Map.put(&2, &1, {scc_exit, scc_peak}))
            tacc2 = Enum.reduce(members, tacc, &Map.put(&2, &1, info))
            {bacc2, tacc2}
        end
      end)

    comp_peak =
      comp_names
      |> Enum.map(fn n -> elem(Map.fetch!(bounds, n), 1) end)
      |> Enum.max(fn -> 0 end)

    need_arena = comp_peak > 0
    arena_cap = if need_arena, do: min(@max_arena_cap, max(65_536, comp_peak + 1)), else: 0

    max_gc_live =
      comp_names
      |> Enum.map(fn n ->
        info = Map.fetch!(tco_info, n)
        if info.need_gc, do: info.live_bytes, else: 0
      end)
      |> Enum.max(fn -> 0 end)

    gc_buf_cap =
      if need_arena and max_gc_live > 0 do
        min(@max_arena_cap, max_gc_live + 1)
      else
        0
      end

    %{
      need_arena: need_arena,
      arena_cap: arena_cap,
      gc_buf_cap: gc_buf_cap,
      tco_info: tco_info
    }
  end

  defp cap_bytes(n), do: min(n, @max_arena_cap + 1)

  defp seq_arena_bounds(terms, tail?, scc_set, bacc, comp_set, known, schema) do
    Enum.reduce(terms, {0, 0}, fn tm, {cur_ex, cur_pk} ->
      {ex, pk} = term_arena_bounds(tm, tail?, scc_set, bacc, comp_set, known, schema)
      {cap_bytes(cur_ex + ex), cap_bytes(max(cur_pk, cur_ex + pk))}
    end)
  end

  defp term_arena_bounds(
         {:let, _n, :erased, _g, _v, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    term_arena_bounds(body, tail?, scc_set, bacc, comp_set, known, schema)
  end

  defp term_arena_bounds(
         {:let, _n, _lay, _g, val, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    {vx, vp} = term_arena_bounds(val, false, scc_set, bacc, comp_set, known, schema)
    {bx, bp} = term_arena_bounds(body, tail?, scc_set, bacc, comp_set, known, schema)
    {cap_bytes(vx + bx), cap_bytes(max(vp, vx + bp))}
  end

  defp term_arena_bounds(
         {:letp, _a, _b, scrut, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    {sx, sp} = term_arena_bounds(scrut, false, scc_set, bacc, comp_set, known, schema)
    {bx, bp} = term_arena_bounds(body, tail?, scc_set, bacc, comp_set, known, schema)
    {cap_bytes(sx + bx), cap_bytes(max(sp, sx + bp))}
  end

  defp term_arena_bounds(
         {:match, {:wrd, _k, :none, []}, arms},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == "wnone" end) do
      {:arm, _, _, body} -> term_arena_bounds(body, tail?, scc_set, bacc, comp_set, known, schema)
      nil -> {0, 0}
    end
  end

  defp term_arena_bounds({:match, scrut, arms}, tail?, scc_set, bacc, comp_set, known, schema) do
    {sx, sp} = term_arena_bounds(scrut, false, scc_set, bacc, comp_set, known, schema)

    {ax, ap} =
      Enum.reduce(arms, {0, 0}, fn {:arm, _ctor, _binders, body}, {mx, mp} ->
        {bx, bp} = term_arena_bounds(body, tail?, scc_set, bacc, comp_set, known, schema)
        {max(mx, bx), max(mp, bp)}
      end)

    {cap_bytes(sx + ax), cap_bytes(max(sp, sx + ap))}
  end

  defp term_arena_bounds({:bcat, _, _} = tm, _tail?, scc_set, bacc, comp_set, known, schema) do
    parts = flatten_cat(tm, :slice)
    {px, pp} = seq_arena_bounds(parts, false, scc_set, bacc, comp_set, known, schema)

    if length(parts) >= 2 do
      {cap_bytes(px + @cap), cap_bytes(max(pp, px + @cap))}
    else
      {px, pp}
    end
  end

  defp term_arena_bounds({:scat, _, _} = tm, _tail?, scc_set, bacc, comp_set, known, schema) do
    parts = flatten_cat(tm, :string)
    {px, pp} = seq_arena_bounds(parts, false, scc_set, bacc, comp_set, known, schema)

    if length(parts) >= 2 do
      {cap_bytes(px + @cap), cap_bytes(max(pp, px + @cap))}
    else
      {px, pp}
    end
  end

  defp term_arena_bounds({:call, name, args}, tail?, scc_set, bacc, comp_set, known, schema)
       when is_binary(name) do
    {ax, ap} = seq_arena_bounds(args, false, scc_set, bacc, comp_set, known, schema)

    {cx, cp} =
      cond do
        tail? and MapSet.member?(scc_set, name) ->
          {0, 0}

        MapSet.member?(comp_set, name) ->
          Map.get(bacc, name, {0, 0})

        true ->
          case Map.get(known, name) do
            %{ret: ret} ->
              ret_b = count_slice_leaves(ret, schema) * @cap
              {ret_b, ret_b}

            _ ->
              {0, 0}
          end
      end

    {cap_bytes(ax + cx), cap_bytes(max(ap, ax + cp))}
  end

  defp term_arena_bounds(t, _tail?, scc_set, bacc, comp_set, known, schema) when is_tuple(t) do
    seq_arena_bounds(Tuple.to_list(t), false, scc_set, bacc, comp_set, known, schema)
  end

  defp term_arena_bounds(t, _tail?, scc_set, bacc, comp_set, known, schema) when is_list(t) do
    seq_arena_bounds(t, false, scc_set, bacc, comp_set, known, schema)
  end

  defp term_arena_bounds(_, _tail?, _scc_set, _bacc, _comp_set, _known, _schema), do: {0, 0}

  # Returns `{reaches_tail?, loop_alloc?}`: whether `tm` can reach a tail call
  # into `scc_set`, and whether any path reaching such a tail call may allocate
  # in `MK-ARENA`. Allocations that occur strictly on loop-exit paths execute at
  # most once per loop entry and do not require TCO arena compaction.
  defp term_loop_alloc(
         {:let, _n, :erased, _g, _v, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    term_loop_alloc(body, tail?, scc_set, bacc, comp_set, known, schema)
  end

  defp term_loop_alloc(
         {:let, _n, _lay, _g, val, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    {_vx, vp} = term_arena_bounds(val, false, scc_set, bacc, comp_set, known, schema)
    {rt?, la?} = term_loop_alloc(body, tail?, scc_set, bacc, comp_set, known, schema)
    {rt?, la? or (vp > 0 and rt?)}
  end

  defp term_loop_alloc(
         {:letp, _a, _b, scrut, body},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    {_sx, sp} = term_arena_bounds(scrut, false, scc_set, bacc, comp_set, known, schema)
    {rt?, la?} = term_loop_alloc(body, tail?, scc_set, bacc, comp_set, known, schema)
    {rt?, la? or (sp > 0 and rt?)}
  end

  defp term_loop_alloc(
         {:match, {:wrd, _k, :none, []}, arms},
         tail?,
         scc_set,
         bacc,
         comp_set,
         known,
         schema
       ) do
    case Enum.find(arms, fn {:arm, n, _, _} -> n == "wnone" end) do
      {:arm, _, _, body} -> term_loop_alloc(body, tail?, scc_set, bacc, comp_set, known, schema)
      nil -> {false, false}
    end
  end

  defp term_loop_alloc({:match, scrut, arms}, tail?, scc_set, bacc, comp_set, known, schema) do
    {_sx, sp} = term_arena_bounds(scrut, false, scc_set, bacc, comp_set, known, schema)

    {any_rt?, any_la?} =
      Enum.reduce(arms, {false, false}, fn {:arm, _ctor, _binders, body}, {rt, la} ->
        {brt, bla} = term_loop_alloc(body, tail?, scc_set, bacc, comp_set, known, schema)
        {rt or brt, la or bla}
      end)

    {any_rt?, any_la? or (sp > 0 and any_rt?)}
  end

  defp term_loop_alloc({:call, name, args}, true, scc_set, bacc, comp_set, known, schema)
       when is_binary(name) do
    if MapSet.member?(scc_set, name) do
      {_ax, ap} = seq_arena_bounds(args, false, scc_set, bacc, comp_set, known, schema)
      {true, ap > 0}
    else
      {false, false}
    end
  end

  defp term_loop_alloc(_tm, _tail?, _scc_set, _bacc, _comp_set, _known, _schema),
    do: {false, false}

  defp fun_uses_views?(fun, schema) do
    Enum.any?(fun.params, &has_view_lay?(Muro.IR.param_lay(&1), schema)) or
      has_view_lay?(fun.ret, schema) or
      term_uses_views?(fun.body)
  end

  defp term_uses_views?(t) when is_tuple(t) and tuple_size(t) > 0 do
    elem(t, 0) in [
      :byt,
      :str,
      :bcat,
      :scat,
      :blen,
      :slen,
      :beq,
      :seq,
      :bsub,
      :bget,
      :btil,
      :baft,
      :bunc,
      :sbytes
    ] or
      t |> Tuple.to_list() |> Enum.any?(&term_uses_views?/1)
  end

  defp term_uses_views?(t) when is_list(t), do: Enum.any?(t, &term_uses_views?/1)
  defp term_uses_views?(_), do: false

  defp has_view_lay?(:slice, _schema), do: true
  defp has_view_lay?(:string, _schema), do: true
  defp has_view_lay?(:bunc, _schema), do: true

  defp has_view_lay?({:pair, a, b}, schema),
    do: has_view_lay?(a, schema) or has_view_lay?(b, schema)

  defp has_view_lay?({:opt, p}, schema), do: has_view_lay?(p, schema)

  defp has_view_lay?({:data, dname}, schema) do
    case Map.get(schema, dname) do
      %{ctors: ctors} ->
        Enum.any?(ctors, fn c -> Enum.any?(c.fields, &has_view_lay?(&1, schema)) end)

      _ ->
        false
    end
  end

  defp has_view_lay?(_, _schema), do: false

  defp count_slice_leaves_params(params, schema) do
    Enum.reduce(params, 0, fn p, acc ->
      acc + count_slice_leaves(Muro.IR.param_lay(p), schema)
    end)
  end

  defp count_slice_leaves(:slice, _schema), do: 1
  defp count_slice_leaves(:string, _schema), do: 1
  defp count_slice_leaves(:bunc, _schema), do: 1

  defp count_slice_leaves({:pair, a, b}, schema),
    do: count_slice_leaves(a, schema) + count_slice_leaves(b, schema)

  defp count_slice_leaves({:opt, p}, schema), do: count_slice_leaves(p, schema)

  defp count_slice_leaves({:data, dname}, schema) do
    case Map.get(schema, dname) do
      %{ctors: ctors} ->
        ctors
        |> Enum.map(fn c -> Enum.reduce(c.fields, 0, &(count_slice_leaves(&1, schema) + &2)) end)
        |> Enum.max(fn -> 0 end)

      _ ->
        0
    end
  end

  defp count_slice_leaves(_, _schema), do: 0

  # -- layouts and data ----------------------------------------------------

  defp schema_of(book) do
    data =
      for %{kind: :data, name: name} = d <- book, into: %{} do
        {name, data_schema(d, book)}
      end

    atoms = Muro.Ast.atoms(book)

    if atoms != [] and not Map.has_key?(data, "Atom") do
      ctors = Enum.map(atoms, &%{name: &1, fields: []})
      Map.put(data, "Atom", %{name: "Atom", bad: nil, ctors: ctors})
    else
      data
    end
  end

  defp data_schema(d, book) do
    cond do
      Map.get(d, :params, []) != [] ->
        %{name: d.name, bad: "cobol: polymorphic data #{d.name}", ctors: []}

      Map.get(d, :indices, []) != [] ->
        %{name: d.name, bad: "cobol: indexed data #{d.name}", ctors: []}

      true ->
        ctors =
          Enum.map(d.ctors, fn c ->
            fields =
              c.type
              |> telescope()
              |> Enum.flat_map(fn {q, a, _x} ->
                if Muro.IR.erased_qty?(q), do: [], else: [type_lay(a, book)]
              end)

            %{name: c.name, fields: fields}
          end)

        bad =
          Enum.find_value(ctors, fn c ->
            Enum.find_value(c.fields, &field_bad(&1, d.name))
          end)

        %{name: d.name, bad: bad, ctors: ctors}
    end
  end

  defp field_bad(:opaque, name), do: "cobol: opaque field in #{name}"
  defp field_bad({:stream, _}, name), do: "cobol: stream in #{name}"
  defp field_bad(:f32, name), do: "cobol: machine in #{name} (f32)"
  defp field_bad({:pair, a, b}, name), do: field_bad(a, name) || field_bad(b, name)
  defp field_bad({:opt, a}, name), do: field_bad(a, name)
  defp field_bad(_, _), do: nil

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_, acc), do: Enum.reverse(acc)

  defp type_lay(:nat, _book), do: :nat
  defp type_lay(:unit, _book), do: :unit
  defp type_lay(:atom, _book), do: {:data, "Atom"}
  defp type_lay(:bytes, _book), do: :slice
  defp type_lay(:slice, _book), do: :slice
  defp type_lay(:string, _book), do: :string
  defp type_lay(:i64, _book), do: :i64
  defp type_lay(:f32ty, _book), do: :f32
  defp type_lay({:word, {:ty, :u8}, []}, _book), do: :u8
  defp type_lay({:word, {:ty, :u32}, []}, _book), do: :u32
  defp type_lay({:word, {:ty, :u64}, []}, _book), do: :u64
  defp type_lay({:word, :bool, []}, _book), do: :wbool
  defp type_lay({:word, {:optk, k}, []}, _book), do: {:opt, word_lay(k)}
  defp type_lay({:word, :opt, [a]}, book), do: {:opt, type_lay(a, book)}
  defp type_lay({:prod, a, b}, book), do: {:pair, type_lay(a, book), type_lay(b, book)}

  defp type_lay({:var, name}, book) do
    if Enum.any?(book, &(Map.get(&1, :kind) == :data and &1.name == name)),
      do: {:data, name},
      else: :opaque
  end

  defp type_lay({:app, f, _}, book), do: type_lay(f, book)
  defp type_lay({:ann, e, _}, book), do: type_lay(e, book)
  defp type_lay({:stream, a}, book), do: {:stream, type_lay(a, book)}
  defp type_lay(_, _), do: :opaque

  defp word_lay(:u8), do: :u8
  defp word_lay(:u32), do: :u32
  defp word_lay(:u64), do: :u64
  defp word_lay(:i64), do: :i64
  defp word_lay(k), do: k

  defp demand_lay(lay, schema, fun) do
    case walk_lay(lay, schema, []) do
      :ok -> :ok
      {:error, msg} -> boom(msg <> mention(fun, msg))
    end
  end

  defp mention(fun, msg) do
    cond do
      String.contains?(msg, " in ") -> ""
      String.starts_with?(msg, "cobol: recursive data") -> ""
      String.starts_with?(msg, "cobol: polymorphic data") -> ""
      String.starts_with?(msg, "cobol: indexed data") -> ""
      String.contains?(msg, fun) -> ""
      true -> " in #{fun}"
    end
  end

  defp walk_lay(:opaque, _schema, _path), do: {:error, "cobol: unsupported"}
  defp walk_lay(:f32, _schema, _path), do: {:error, "cobol: machine"}
  defp walk_lay({:stream, _}, _schema, _path), do: {:error, "cobol: stream"}

  defp walk_lay(lay, _schema, _path)
       when lay in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :slice, :string, :bunc],
       do: :ok

  defp walk_lay({:pair, a, b}, schema, path) do
    with :ok <- walk_lay(a, schema, path), do: walk_lay(b, schema, path)
  end

  defp walk_lay({:opt, a}, schema, path), do: walk_lay(a, schema, path)

  defp walk_lay({:data, name}, schema, path) do
    cond do
      name in path ->
        {:error, "cobol: recursive data #{name}"}

      not Map.has_key?(schema, name) ->
        {:error, "cobol: opaque field in #{name}"}

      schema[name].bad != nil ->
        {:error, schema[name].bad}

      true ->
        schema[name].ctors
        |> Enum.flat_map(& &1.fields)
        |> Enum.reduce_while(:ok, fn lay, :ok ->
          case walk_lay(lay, schema, [name | path]) do
            :ok -> {:cont, :ok}
            err -> {:halt, err}
          end
        end)
    end
  end

  defp walk_lay(_lay, _schema, _path), do: {:error, "cobol: unsupported"}

  defp ctor(schema, data, name) do
    case schema[data] do
      %{ctors: ctors} ->
        case Enum.find_index(ctors, &(&1.name == name)) do
          nil -> boom("cobol: unsupported in data #{data}")
          i -> {i, Enum.at(ctors, i)}
        end

      _ ->
        boom("cobol: unsupported in data #{data}")
    end
  end

  defp refuse_term(t, name) do
    cond do
      term_has?(t, :bfold) -> boom("cobol: fold in #{name}")
      term_has?(t, :lam) -> boom("cobol: lambda in #{name}")
      term_has?(t, :f32) -> boom("cobol: machine in #{name} (f32)")
      stream_term?(t) -> boom("cobol: stream in #{name}")
      true -> :ok
    end
  end

  defp stream_term?(t), do: term_has?(t, :uncons) or term_has?(t, :stream) or term_has?(t, :nu)

  defp term_has?(t, tag) when is_tuple(t) and tuple_size(t) > 0 do
    elem(t, 0) == tag or t |> Tuple.to_list() |> Enum.any?(&term_has?(&1, tag))
  end

  defp term_has?(t, tag) when is_list(t), do: Enum.any?(t, &term_has?(&1, tag))
  defp term_has?(_, _), do: false

  # -- statements ----------------------------------------------------------

  defp comp!(tm, dest, st) do
    # A split that reuses a scan has to read that record before the
    # destination overwrites it. The usual case is the next trim, which
    # compiles its argument into the same parameter slot.
    st = forget_scans_for(st, dest, tm)

    case Map.get(st, :direct_ext) do
      %{view_dest: ^dest} = dext ->
        comp_direct_ext!(tm, dest, dext, st)

      _ ->
        comp_inner!(tm, dest, st)
    end
  end

  defp comp_inner!(tm, dest, st) do
    case comp(tm, dest, st) do
      {:ok, st} -> st
      {:error, msg} -> boom(msg)
    end
  end

  defp comp_direct_ext!({:let, _, _, _, _, _} = tm, dest, _dext, st),
    do: comp_inner!(tm, dest, st)

  defp comp_direct_ext!({:letp, _, _, _, _} = tm, dest, _dext, st),
    do: comp_inner!(tm, dest, st)

  defp comp_direct_ext!({:match, _, _} = tm, dest, _dext, st),
    do: comp_inner!(tm, dest, st)

  defp comp_direct_ext!(:abort, dest, _dext, st),
    do: comp_inner!(:abort, dest, st)

  defp comp_direct_ext!(
         {:call, name, _} = tm,
         dest,
         _dext,
         %{tail: true, tco_mode: :self, fun: name} = st
       ) do
    comp_inner!(tm, dest, st)
  end

  defp comp_direct_ext!(
         {:call, name, _} = tm,
         dest,
         _dext,
         %{tail: true, tco_mode: :mutual, scc_peers: peers} = st
       )
       when is_map_key(peers, name) do
    comp_inner!(tm, dest, st)
  end

  defp comp_direct_ext!(
         {:call, name, args},
         dest,
         %{shared_out?: true} = dext,
         %{tail: true, direct_out_funs: dof} = st
       ) do
    if MapSet.member?(dof, name) and Map.has_key?(st.internal_funs, name) do
      comp_internal_perform_call(name, args, dest, st, true, false)
    else
      tail = st.tail
      st = comp_inner!({:call, name, args}, dest, %{st | direct_ext: nil, tail: false})
      {exp_ls, st} = export_abi_lines(dest, dext.ext, dext.kind, st)
      emit(%{st | direct_ext: dext, tail: tail}, exp_ls)
    end
  end

  defp comp_direct_ext!({:bcat, _, _} = tm, dest, %{kind: :slice} = dext, st) do
    bin_cat_direct(tm, dest, dext, st)
  end

  defp comp_direct_ext!({:scat, _, _} = tm, dest, %{kind: :string} = dext, st) do
    bin_cat_direct(tm, dest, dext, st)
  end

  defp comp_direct_ext!({:byt, bin}, _dest, %{ext: ext, kind: :slice}, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    emit_blob_ext(ext, bin, nil, st)
  end

  defp comp_direct_ext!({:str, bin}, _dest, %{ext: ext, kind: :string}, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    emit_blob_ext(ext, bin, Muro.Print.scalar_count(bin), st)
  end

  defp comp_direct_ext!(tm, dest, %{ext: ext, kind: kind} = dext, st) do
    tail = st.tail
    st = comp_inner!(tm, dest, %{st | direct_ext: nil, tail: false})
    {exp_ls, st} = export_abi_lines(dest, ext, kind, st)
    emit(%{st | direct_ext: dext, tail: tail}, exp_ls)
  end

  defp forget_scans_for(st, dest, tm) do
    keep = reuse_key(tm, st)

    scans =
      scans_of(st)
      |> Map.reject(fn {key, rec} ->
        key != keep and scan_conflicts?(elem(key, 0), rec, dest)
      end)

    %{st | scans: scans}
  end

  defp reuse_key({:btil, {:var, _} = s, b}, st), do: reuse_key_of(s, b, st)
  defp reuse_key({:baft, {:var, _} = s, b}, st), do: reuse_key_of(s, b, st)
  defp reuse_key(_, _), do: nil

  defp reuse_key_of(s, b, st) do
    case lit_byte(b) do
      {:ok, n} ->
        case reusable_scan(s, n, st) do
          {_, src} -> {slice_root(src), n}
          nil -> nil
        end

      :error ->
        nil
    end
  end

  defp eval_ro({:var, name}, _lay, st) do
    src = Map.get(st.env, name) || boom("cobol: unsupported in #{st.fun}")
    {src, st}
  end

  defp eval_ro(tm, lay, st) do
    {tmp, st} = alloc(lay, st)
    tail = st.tail
    dext = Map.get(st, :direct_ext)
    st = comp!(tm, tmp, %{st | tail: false, direct_ext: nil})
    {tmp, %{st | tail: tail, direct_ext: dext}}
  end

  defp comp({:let, _name, :erased, _g, _val, body}, dest, st), do: {:ok, comp!(body, dest, st)}

  defp comp({:let, name, lay, _g, {:var, src_name}, body}, dest, st) do
    src = Map.get(st.env, src_name) || boom("cobol: unsupported in #{st.fun}")
    outer = st
    st = %{st | env: Map.put(st.env, name, src), lays: Map.put(st.lays, name, lay)}
    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays}}
  end

  defp comp({:let, name, lay, _g, val, body}, dest, st) do
    demand_lay(lay, st.schema, st.fun)
    {tmp, st} = alloc(lay, st)
    tail = st.tail
    st = comp!(val, tmp, %{st | tail: false})
    outer = st
    st = %{st | env: Map.put(st.env, name, tmp), lays: Map.put(st.lays, name, lay), tail: tail}
    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays, tail: tail}}
  end

  defp comp({:letp, a, b, scrut, body}, dest, st) do
    lay = lay_of(scrut, st)
    {la, lb} = pair_halves(lay)
    tail = st.tail
    {place, st} = eval_ro(scrut, lay, %{st | tail: false})
    outer = st

    st = %{
      st
      | env: st.env |> Map.put(a, piece(place, "A")) |> Map.put(b, piece(place, "R")),
        lays: st.lays |> Map.put(a, la) |> Map.put(b, lb),
        tail: tail
    }

    st = comp!(body, dest, st)
    {:ok, %{st | env: outer.env, lays: outer.lays, tail: tail}}
  end

  defp comp({:match, {:wrd, _k, :none, []}, arms}, dest, st) do
    none = arm!(arms, "wnone")
    {:ok, comp!(arm_body(none), dest, st)}
  end

  # Fused match on sliceGet (avoids Opt U8 temp allocation and tag write/test).
  defp comp({:match, {:bget, s, i}, arms}, dest, st) do
    some = arm!(arms, "wsome")
    none = arm!(arms, "wnone")
    [binder] = suc_binders(some)
    tail = st.tail
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {bvar, st} = alloc(:u8, st)

    bound = %{
      st
      | env: Map.put(st.env, binder, bvar),
        lays: Map.put(st.lays, binder, :u8),
        tail: tail
    }

    {slines, st} = isolate(st, bound, fn s2 -> comp!(arm_body(some), dest, s2) end)
    {nlines, st} = isolate(st, %{st | tail: tail}, fn s2 -> comp!(arm_body(none), dest, s2) end)
    {:ok, emit_fused_bget(ss, i, bvar, slines, nlines, %{st | tail: tail})}
  end

  # Fused match on sliceUncons in view mode (avoids Bunc temp).
  defp comp({:match, {:bunc, s}, arms}, dest, %{views?: true} = st) do
    just = arm!(arms, "just")
    nothing = arm!(arms, "nothing")
    [binder] = suc_binders(just)
    tail = st.tail
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {pair_var, st} = alloc({:pair, :u8, :slice}, st)
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")
    byte = piece(pair_var, "A")
    rest = piece(pair_var, "R")

    bound = %{
      st
      | env: Map.put(st.env, binder, pair_var),
        lays: Map.put(st.lays, binder, {:pair, :u8, :slice}),
        tail: tail
    }

    {jlines, st} = isolate(st, bound, fn s2 -> comp!(arm_body(just), dest, s2) end)

    {nlines, st} =
      isolate(st, %{st | tail: tail}, fn s2 -> comp!(arm_body(nothing), dest, s2) end)

    lines =
      [
        "IF #{sl} > 0",
        "SET ADDRESS OF MK-VA TO #{sp}",
        "MOVE MK-VA(#{so}:1) TO MK-X",
        "MOVE MK-N TO #{byte}",
        "SET #{piece(rest, "P")} TO #{sp}",
        "MOVE #{so} TO #{piece(rest, "O")}",
        "ADD 1 TO #{piece(rest, "O")}",
        "MOVE #{sl} TO #{piece(rest, "L")}",
        "SUBTRACT 1 FROM #{piece(rest, "L")}"
      ] ++ jlines ++ ["ELSE"] ++ nlines ++ ["END-IF"]

    {:ok, emit(%{st | tail: tail, need_views: true}, lines)}
  end

  defp comp({:match, scrut, arms}, dest, st) do
    # A starts-with match compares the prefix on its own. Emitting the
    # length test as well rebuilds the literal as a slice first.
    case fold_prefix_match(scrut, arms) do
      {:ok, eq} ->
        comp(eq, dest, st)

      :keep ->
        comp_match(scrut, arms, dest, st)
    end
  end

  defp comp({:var, name}, dest, st) do
    src = Map.get(st.env, name) || boom("cobol: unsupported in #{st.fun}")
    lay = Map.get(st.lays, name) || boom("cobol: unsupported in #{st.fun}")
    {:ok, emit(st, move_lines(src, dest, lay, st))}
  end

  # starts-with of a byte literal is a length test plus one compare.
  # Left as a call, the literal is a slice parameter and the body rebuilds
  # both views before memcmp. The hot HTCPCP path does this on every header.
  defp comp({:call, name, [s, {:byt, bin}]}, dest, st) when is_binary(bin) do
    if prefix_fn?(name, st) do
      {:ok, emit_prefix_test(s, bin, dest, st)}
    else
      comp_call(name, [s, {:byt, bin}], dest, st)
    end
  end

  defp comp({:call, name, args}, dest, st), do: comp_call(name, args, dest, st)

  defp comp({:pair, a, b}, dest, st) do
    {:pair, _la, _lb} = Map.fetch!(st.places, dest)
    tail = st.tail
    st = comp!(a, piece(dest, "A"), %{st | tail: false})
    st = comp!(b, piece(dest, "R"), st)
    {:ok, %{st | tail: tail}}
  end

  defp comp({:con, data, ctor, fields}, dest, st) do
    {index, spec} = ctor(st.schema, data, ctor)

    if length(fields) != length(spec.fields) do
      boom("cobol: unsupported in #{st.fun}")
    end

    tail = st.tail
    st = %{st | tail: false}

    # Functional record-update optimization: if >= 4 fields copy verbatim from
    # the same source record at the same indices, copy the whole record once
    # and overwrite only the fields that changed.
    base_update =
      if st.views? and length(fields) >= 4 and
           int_lay_size({:data, data}, st.schema) <= @group_move_limit do
        find_record_update_base(fields, index, data, dest, st)
      else
        nil
      end

    st =
      case base_update do
        nil ->
          {glines, st} = move_const(st, :u16, index, piece(dest, "G"))
          st = emit(st, glines)

          fields
          |> Enum.with_index()
          |> Enum.reduce(st, fn {tm, i}, st ->
            comp!(tm, piece(dest, "C#{index}F#{i}"), st)
          end)

        best_base ->
          st = emit(st, maybe_move(best_base, dest))

          fields
          |> Enum.with_index()
          |> Enum.reduce(st, fn {tm, i}, st ->
            expected = piece(best_base, "C#{index}F#{i}")

            case tm do
              {:var, v} when is_map_key(st.env, v) and :erlang.map_get(v, st.env) == expected ->
                st

              _ ->
                comp!(tm, piece(dest, "C#{index}F#{i}"), st)
            end
          end)
      end

    {:ok, %{st | tail: tail}}
  end

  defp comp(:ze, dest, st), do: {:ok, emit(st, ["MOVE ZERO TO #{dest}"])}
  defp comp(:tt, dest, st), do: {:ok, emit(st, ["MOVE ZERO TO #{dest}"])}

  defp comp(:abort, _dest, st),
    do: {:ok, emit(st, ["DISPLAY \"cobol: abort\" UPON SYSERR", "STOP RUN RETURNING 1"])}

  defp comp({:nat, n}, dest, st) when is_integer(n) and n >= 0 do
    if n >= @u64, do: boom("cobol: nat literal")
    {ls, st} = move_const(st, :u64, n, dest)
    {:ok, emit(st, ls)}
  end

  defp comp({:su, t}, dest, st) do
    {src, st} = eval_ro(t, :nat, %{st | tail: false})

    lines =
      [
        "IF #{src} = #{@u64max}",
        "PERFORM MURO-NAT-TRAP",
        "END-IF"
      ] ++
        if(src == dest, do: [], else: ["MOVE #{src} TO #{dest}"]) ++
        ["ADD 1 TO #{dest}"]

    {:ok, emit(st, lines)}
  end

  defp comp({:byt, bin}, dest, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    {:ok, emit_blob(dest, bin, nil, st)}
  end

  defp comp({:str, bin}, dest, st) when is_binary(bin) do
    if byte_size(bin) > @cap, do: boom("cobol: slice literal exceeds #{@cap}")
    {:ok, emit_blob(dest, bin, Muro.Print.scalar_count(bin), st)}
  end

  defp comp({:bcat, _, _} = tm, dest, st), do: {:ok, bin_cat(tm, dest, st, :slice)}
  defp comp({:scat, _, _} = tm, dest, st), do: {:ok, bin_cat(tm, dest, st, :string)}

  defp comp({:blen, a}, dest, st) do
    case a do
      {:byt, bin} ->
        {ls, st} = move_const(st, :u64, byte_size(bin), dest)
        {:ok, emit(st, ls)}

      _ ->
        {ss, st} = eval_ro(a, :slice, %{st | tail: false})
        {:ok, emit(st, ["MOVE ZERO TO #{dest}", "ADD #{piece(ss, "L")} TO #{dest}"])}
    end
  end

  defp comp({:slen, a}, dest, st) do
    case a do
      {:str, bin} ->
        {ls, st} = move_const(st, :u64, Muro.Print.scalar_count(bin), dest)
        {:ok, emit(st, ls)}

      _ ->
        {ss, st} = eval_ro(a, :string, %{st | tail: false})
        {:ok, emit(st, ["MOVE ZERO TO #{dest}", "ADD #{piece(ss, "C")} TO #{dest}"])}
    end
  end

  defp comp({:beq, a, b}, dest, st), do: {:ok, bin_eq(a, b, dest, st, :slice)}
  defp comp({:seq, a, b}, dest, st), do: {:ok, bin_eq(a, b, dest, st, :string)}

  defp comp({:eqci, name, expr, bin}, dest, st) when is_binary(name) and is_binary(bin) do
    if byte_size(bin) > @eq_ci_unroll do
      comp_call(name, [expr, {:byt, bin}], dest, st)
    else
      {:ok, emit_eq_ci_lit(expr, bin, dest, st)}
    end
  end

  defp comp({:bsub, s, off, len}, dest, st), do: {:ok, comp_bsub(s, off, len, dest, st)}
  defp comp({:bget, s, i}, dest, st), do: {:ok, comp_bget(s, i, dest, st)}
  defp comp({:btil, s, b}, dest, st), do: {:ok, split_lines(s, b, dest, st, :til)}
  defp comp({:baft, s, b}, dest, st), do: {:ok, split_lines(s, b, dest, st, :aft)}

  defp comp({:bunc, s}, dest, st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {:ok, emit_uncons(ss, dest, st)}
  end

  defp comp({:sbytes, s}, dest, st) do
    {ss, st} = eval_ro(s, :string, %{st | tail: false})

    if st.views? do
      lines = [
        "SET #{piece(dest, "P")} TO #{piece(ss, "P")}",
        "MOVE #{piece(ss, "O")} TO #{piece(dest, "O")}",
        "MOVE #{piece(ss, "L")} TO #{piece(dest, "L")}"
      ]

      {:ok, emit(%{st | need_views: true}, lines)}
    else
      lines = [
        "MOVE #{piece(ss, "L")} TO #{piece(dest, "L")}",
        "IF #{piece(ss, "L")} > 0",
        "MOVE #{piece(ss, "B")}(1:#{piece(ss, "L")}) TO #{piece(dest, "B")}(1:#{piece(ss, "L")})",
        "END-IF"
      ]

      {:ok, emit(st, lines)}
    end
  end

  defp comp({:wrd, k, op, args}, dest, st), do: {:ok, comp_word(k, op, args, dest, st)}
  defp comp(_other, _dest, st), do: {:error, "cobol: unsupported in #{st.fun}"}

  defp comp_match(scrut, arms, dest, st) do
    case lay_of(scrut, st) do
      :abort ->
        {:ok, comp!(scrut, dest, st)}

      :wbool ->
        tarm = arm!(arms, "wtrue")
        farm = arm!(arms, "wfalse")
        {:ok, comp_cond(scrut, arm_body(tarm), arm_body(farm), dest, st)}

      lay ->
        demand_lay(lay, st.schema, st.fun)
        tail = st.tail
        {place, st} = eval_ro(scrut, lay, %{st | tail: false})
        {:ok, match_on(lay, place, arms, dest, %{st | tail: tail})}
    end
  end

  defp find_record_update_base(fields, index, data, dest, st) do
    counts =
      fields
      |> Enum.with_index()
      |> Enum.reduce(%{}, fn {tm, i}, acc ->
        suf = "-C#{index}F#{i}"

        case tm do
          {:var, v} when is_map_key(st.env, v) ->
            place = Map.fetch!(st.env, v)

            if String.ends_with?(place, suf) do
              base = String.slice(place, 0, byte_size(place) - byte_size(suf))

              if base != dest and Map.get(st.places, base) == {:data, data} do
                Map.update(acc, base, 1, &(&1 + 1))
              else
                acc
              end
            else
              acc
            end

          _ ->
            acc
        end
      end)

    case Enum.max_by(counts, fn {_b, c} -> c end, fn -> nil end) do
      {best_base, c} when c >= 4 -> best_base
      _ -> nil
    end
  end

  # -- call emission helpers -----------------------------------------------

  defp comp_self_tco_call(args, st) do
    comp_tco_call(st.loop_label, st.self_targets, args, st)
  end

  defp comp_mutual_tco_call(name, args, st) do
    %{label: label, targets: targets} = Map.fetch!(st.scc_peers, name)
    comp_tco_call(label, targets, args, st)
  end

  defp comp_tco_call(label, targets, args, st) do
    arg_target_pairs = Enum.zip(args, targets)
    n = length(arg_target_pairs)

    {queued, st} =
      arg_target_pairs
      |> Enum.with_index()
      |> Enum.reduce({[], %{st | tail: false}}, fn {{arg, {target, lay}}, idx}, {q, st} ->
        case arg do
          {:var, vname}
          when is_map_key(st.env, vname) and :erlang.map_get(vname, st.env) == target ->
            {q, st}

          _ ->
            later_args =
              arg_target_pairs
              |> Enum.drop(idx + 1)
              |> Enum.map(&elem(&1, 0))

            alias_self? = expr_mentions_place?(arg, target, st.env)
            alias_later? = Enum.any?(later_args, &expr_mentions_place?(&1, target, st.env))
            alias_queued? = Enum.any?(q, fn {src, _, _} -> same_place_root?(src, target) end)

            if not alias_self? and not alias_later? and not alias_queued? do
              {q, comp!(arg, target, st)}
            else
              case arg do
                {:var, vname} when is_map_key(st.env, vname) ->
                  src = Map.fetch!(st.env, vname)

                  src_written_before? =
                    Enum.any?(Enum.take(arg_target_pairs, n), fn {_, {t2, _}} ->
                      same_place_root?(src, t2)
                    end)

                  if src_written_before? do
                    {tmp, st} = alloc(lay, st)
                    st = emit(st, move_lines(src, tmp, lay, st))
                    {[{tmp, target, lay} | q], st}
                  else
                    {[{src, target, lay} | q], st}
                  end

                _ ->
                  {tmp, st} = alloc(lay, st)
                  st = comp!(arg, tmp, st)
                  {[{tmp, target, lay} | q], st}
              end
            end
        end
      end)

    moves =
      queued
      |> Enum.reverse()
      |> Enum.flat_map(fn {src, target, lay} -> move_lines(src, target, lay, st) end)

    gc = if st.need_gc, do: gc_compact_lines(targets, st), else: []
    emit(%{st | tail: true}, moves ++ gc ++ ["GO TO #{label}"])
  end

  defp comp_internal_perform_call(name, args, dest, st, direct_out?, tail_goto?) do
    info = Map.fetch!(st.internal_funs, name)
    tail = st.tail
    dext = Map.get(st, :direct_ext)
    pairs = Enum.zip(args, info.param_slots)

    {queued, ptr_srcs, st} =
      pairs
      |> Enum.with_index()
      |> Enum.reduce({[], [], %{st | tail: false, direct_ext: nil}}, fn {{arg, ps}, idx},
                                                                        {q, psrcs, st} ->
        later_has_call? =
          pairs
          |> Enum.drop(idx + 1)
          |> Enum.any?(fn {a2, _} -> term_has?(a2, :call) end)

        if ps.by_ptr do
          {src, st} =
            case arg do
              {:var, vname} when is_map_key(st.env, vname) ->
                {Map.fetch!(st.env, vname), st}

              _ ->
                {tmp, st} = alloc(ps.lay, st)
                {tmp, comp!(arg, tmp, st)}
            end

          if later_has_call? do
            {[{:ptr, src, ps.ptr} | q], [src | psrcs], st}
          else
            {q, [src | psrcs], emit(st, ["SET #{ps.ptr} TO ADDRESS OF #{src}"])}
          end
        else
          if not later_has_call? do
            {q, psrcs, comp!(arg, ps.slot, st)}
          else
            case arg do
              {:var, vname} when is_map_key(st.env, vname) ->
                {[{:val, Map.fetch!(st.env, vname), ps.slot, ps.lay} | q], psrcs, st}

              _ ->
                {tmp, st} = alloc(ps.lay, st)
                st = comp!(arg, tmp, st)
                {[{:val, tmp, ps.slot, ps.lay} | q], psrcs, st}
            end
          end
        end
      end)

    moves =
      queued
      |> Enum.reverse()
      |> Enum.flat_map(fn
        {:ptr, src, ptr_name} -> ["SET #{ptr_name} TO ADDRESS OF #{src}"]
        {:val, src, target, lay} -> move_lines(src, target, lay, st)
      end)

    # Every PERFORM can overwrite its own parameter slots, its return slot,
    # and transitively any other callee's slots. Keeping scan offsets in
    # caller-owned temps lets cached scans survive across PERFORMs safely.
    st =
      if Enum.any?(info.param_slots, & &1.by_ptr) do
        %{st | scans: %{}}
      else
        st
        |> forget_scans(info.ret_slot)
        |> forget_scans(dest)
        |> forget_param_scans(info.param_slots)
        |> forget_callee_scans()
      end

    cond do
      direct_out? or tail_goto? ->
        emit(%{st | tail: tail, direct_ext: dext}, moves ++ ["GO TO P-F#{info.idx}"])

      info.ret_by_ptr ->
        alias? = Enum.any?(ptr_srcs, &same_place_root?(&1, dest))

        if alias? do
          {rtmp, st} = alloc(info.fun.ret, st)

          emit(
            %{st | tail: tail, direct_ext: dext},
            moves ++
              ["SET #{info.ret_ptr} TO ADDRESS OF #{rtmp}", "PERFORM #{info.perform}"] ++
              move_lines(rtmp, dest, info.fun.ret, st)
          )
        else
          emit(
            %{st | tail: tail, direct_ext: dext},
            moves ++ ["SET #{info.ret_ptr} TO ADDRESS OF #{dest}", "PERFORM #{info.perform}"]
          )
        end

      true ->
        ret_moves = move_lines(info.ret_slot, dest, info.fun.ret, st)

        emit(
          %{st | tail: tail, direct_ext: dext},
          moves ++ ["PERFORM #{info.perform}"] ++ ret_moves
        )
    end
  end

  defp comp_external_call(fun, args, lays, dest, st) do
    tail = st.tail
    st = %{st | tail: false}

    if st.views? do
      {arg_places, st} =
        Enum.zip(args, lays)
        |> Enum.reduce({[], st}, fn {arg, lay}, {acc, st} ->
          if needs_abi_conv?(lay) do
            {tv, st} = eval_ro(arg, lay, st)
            {ext, st} = alloc_ext(lay, st)
            {ls, st} = export_abi_lines(tv, ext, lay, st)
            {[ext | acc], emit(st, ls)}
          else
            {p, st} = eval_ro(arg, lay, st)
            {[p | acc], st}
          end
        end)

      arg_places = Enum.reverse(arg_places)
      # The callee receives a copy of each slice. Only the return slot and
      # any callee slots reachable through an ENTRY can change.
      st = st |> forget_scans(dest) |> forget_callee_scans()

      if needs_abi_conv?(fun.ret) do
        {ext_ret, st} = alloc_ext(fun.ret, st)
        using = Enum.join(arg_places ++ [ext_ret], " ")
        st = emit(st, ["CALL \"#{fun.id}\" USING BY REFERENCE #{using}"])
        {imp_ls, st} = import_abi_owned(ext_ret, dest, fun.ret, st)
        emit(%{st | tail: tail}, imp_ls)
      else
        direct_dest? = not Enum.any?(arg_places, &same_place_root?(&1, dest))

        if direct_dest? do
          using = Enum.join(arg_places ++ [dest], " ")
          emit(%{st | tail: tail}, ["CALL \"#{fun.id}\" USING BY REFERENCE #{using}"])
        else
          {ret, st} = alloc(fun.ret, st)
          using = Enum.join(arg_places ++ [ret], " ")

          emit(
            %{st | tail: tail},
            ["CALL \"#{fun.id}\" USING BY REFERENCE #{using}"] ++
              move_lines(ret, dest, fun.ret, st)
          )
        end
      end
    else
      {arg_places, st} =
        Enum.zip(args, lays)
        |> Enum.reduce({[], st}, fn {arg, lay}, {acc, st} ->
          {p, st} = eval_ro(arg, lay, st)
          {[p | acc], st}
        end)

      arg_places = Enum.reverse(arg_places)
      st = forget_scans(st, dest)

      # Guard against caller aliasing P_i and RET when dest is external RET.
      can_direct_dest? =
        dest != "RET" and not Enum.any?(arg_places, &same_place_root?(&1, dest))

      if can_direct_dest? do
        using = Enum.join(arg_places ++ [dest], " ")
        emit(%{st | tail: tail}, ["CALL \"#{fun.id}\" USING BY REFERENCE #{using}"])
      else
        {ret, st} = alloc(fun.ret, st)
        using = Enum.join(arg_places ++ [ret], " ")

        emit(
          %{st | tail: tail},
          ["CALL \"#{fun.id}\" USING BY REFERENCE #{using}"] ++
            move_lines(ret, dest, fun.ret, st)
        )
      end
    end
  end

  defp expr_mentions_place?({:var, name}, target, env) do
    case Map.get(env, name) do
      nil -> false
      place -> same_place_root?(place, target)
    end
  end

  defp expr_mentions_place?({:let, name, _lay, _g, val, body}, target, env) do
    expr_mentions_place?(val, target, env) or
      expr_mentions_place?(body, target, Map.delete(env, name))
  end

  defp expr_mentions_place?({:letp, a, b, scrut, body}, target, env) do
    expr_mentions_place?(scrut, target, env) or
      expr_mentions_place?(body, target, env |> Map.delete(a) |> Map.delete(b))
  end

  defp expr_mentions_place?({:match, scrut, arms}, target, env) do
    expr_mentions_place?(scrut, target, env) or
      Enum.any?(arms, fn {:arm, _, binders, body} ->
        env2 = Enum.reduce(binders, env, &Map.delete(&2, &1))
        expr_mentions_place?(body, target, env2)
      end)
  end

  defp expr_mentions_place?(t, target, env) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&expr_mentions_place?(&1, target, env))
  end

  defp expr_mentions_place?(t, target, env) when is_list(t) do
    Enum.any?(t, &expr_mentions_place?(&1, target, env))
  end

  defp expr_mentions_place?(_, _, _), do: false

  defp same_place_root?(a, b) do
    a == b or String.starts_with?(a, b <> "-") or String.starts_with?(b, a <> "-")
  end

  # -- direct condition compilation ----------------------------------------

  defp comp_cond({:wrd, _k, true, []}, then_tm, _else_tm, dest, st), do: comp!(then_tm, dest, st)
  defp comp_cond({:wrd, _k, false, []}, _then_tm, else_tm, dest, st), do: comp!(else_tm, dest, st)

  defp comp_cond(cond_tm, then_tm, else_tm, dest, st) do
    tail = st.tail

    case try_simple_cond(cond_tm, %{st | tail: false}) do
      {:ok, expr_str, st} ->
        {tlines, st} = isolate(st, %{st | tail: tail}, fn s -> comp!(then_tm, dest, s) end)
        {flines, st} = isolate(st, %{st | tail: tail}, fn s -> comp!(else_tm, dest, s) end)
        emit(%{st | tail: tail}, ["IF #{expr_str}"] ++ tlines ++ ["ELSE"] ++ flines ++ ["END-IF"])

      :complex ->
        {flag, st} = comp_bool_flag(cond_tm, %{st | tail: false})
        {tlines, st} = isolate(st, %{st | tail: tail}, fn s -> comp!(then_tm, dest, s) end)
        {flines, st} = isolate(st, %{st | tail: tail}, fn s -> comp!(else_tm, dest, s) end)
        emit(%{st | tail: tail}, ["IF #{flag} = 1"] ++ tlines ++ ["ELSE"] ++ flines ++ ["END-IF"])
    end
  end

  # Compile pure side-effect-free comparisons and short-circuit AND/OR/NOT
  # combinations directly into a COBOL IF expression without temp WBool writes.
  defp try_simple_cond({:var, name}, st) do
    src = Map.get(st.env, name) || boom("cobol: unsupported in #{st.fun}")
    {:ok, "#{src} = 1", st}
  end

  defp try_simple_cond({:wrd, :u64, op, [{:blen, s}, {:wrd, :u64, {:lit, :u64, n}, []}]}, st)
       when op in [:eq, :lt, :le] and n <= @u32max do
    case s do
      {:var, _} ->
        {sv, st} = eval_ro(s, :slice, st)
        {:ok, "#{piece(sv, "L")} #{rel_op(op)} #{n}", st}

      _ ->
        :complex
    end
  end

  defp try_simple_cond({:wrd, :u64, op, [{:wrd, :u64, {:lit, :u64, n}, []}, {:blen, s}]}, st)
       when op in [:eq, :lt, :le] and n <= @u32max do
    case s do
      {:var, _} ->
        {sv, st} = eval_ro(s, :slice, st)
        {:ok, "#{piece(sv, "L")} #{flip_rel_op(op)} #{n}", st}

      _ ->
        :complex
    end
  end

  defp try_simple_cond({:wrd, :u64, op, [{:blen, a}, {:blen, b}]}, st)
       when op in [:eq, :lt, :le] do
    case {a, b} do
      {{:var, _}, {:var, _}} ->
        {va, st} = eval_ro(a, :slice, st)
        {vb, st} = eval_ro(b, :slice, st)
        {:ok, "#{piece(va, "L")} #{rel_op(op)} #{piece(vb, "L")}", st}

      _ ->
        :complex
    end
  end

  defp try_simple_cond({:wrd, k, op, [a, b]}, st) when op in [:eq, :lt, :le] do
    if simple_operand?(a) and simple_operand?(b) do
      {oa, st} = comp_cmp_operand(k, a, st)
      {ob, st} = comp_cmp_operand(k, b, st)
      {:ok, "#{oa} #{rel_op(op)} #{ob}", st}
    else
      :complex
    end
  end

  defp try_simple_cond({:beq, {:var, _} = s, {:byt, ""}}, st) do
    {sv, st} = eval_ro(s, :slice, st)
    {:ok, "#{piece(sv, "L")} = 0", st}
  end

  defp try_simple_cond({:beq, {:byt, ""}, {:var, _} = s}, st) do
    {sv, st} = eval_ro(s, :slice, st)
    {:ok, "#{piece(sv, "L")} = 0", st}
  end

  defp try_simple_cond({:seq, {:var, _} = s, {:str, ""}}, st) do
    {sv, st} = eval_ro(s, :string, st)
    {:ok, "#{piece(sv, "L")} = 0", st}
  end

  defp try_simple_cond({:seq, {:str, ""}, {:var, _} = s}, st) do
    {sv, st} = eval_ro(s, :string, st)
    {:ok, "#{piece(sv, "L")} = 0", st}
  end

  defp try_simple_cond({:match, inner, arms}, st) do
    if lay_of(inner, st) == :wbool do
      tb = arms |> arm!("wtrue") |> arm_body()
      fb = arms |> arm!("wfalse") |> arm_body()

      cond do
        tb == {:wrd, :bool, true, []} ->
          with {:ok, e1, st} <- try_simple_cond(inner, st),
               {:ok, e2, st} <- try_simple_cond(fb, st) do
            {:ok, "(#{e1} OR #{e2})", st}
          end

        fb == {:wrd, :bool, false, []} ->
          with {:ok, e1, st} <- try_simple_cond(inner, st),
               {:ok, e2, st} <- try_simple_cond(tb, st) do
            {:ok, "(#{e1} AND #{e2})", st}
          end

        tb == {:wrd, :bool, false, []} and fb == {:wrd, :bool, true, []} ->
          with {:ok, e1, st} <- try_simple_cond(inner, st) do
            {:ok, "NOT (#{e1})", st}
          end

        true ->
          :complex
      end
    else
      :complex
    end
  end

  defp try_simple_cond(_, _st), do: :complex

  defp simple_operand?({:var, _}), do: true
  defp simple_operand?({:wrd, _, {:lit, _, _}, []}), do: true
  defp simple_operand?(_), do: false

  # Compile a general :wbool expression into a 0/1 flag (usually MK-F or a fresh
  # temp if subexpressions might clobber MK-F), avoiding redundant branches.
  defp comp_bool_flag({:wrd, :u64, op, [{:blen, s}, {:wrd, :u64, {:lit, :u64, n}, []}]}, st)
       when op in [:eq, :lt, :le] and n <= @u32max do
    {sv, st} = eval_ro(s, :slice, st)
    emit_flag_cond("#{piece(sv, "L")} #{rel_op(op)} #{n}", st)
  end

  defp comp_bool_flag({:wrd, :u64, op, [{:wrd, :u64, {:lit, :u64, n}, []}, {:blen, s}]}, st)
       when op in [:eq, :lt, :le] and n <= @u32max do
    {sv, st} = eval_ro(s, :slice, st)
    emit_flag_cond("#{piece(sv, "L")} #{flip_rel_op(op)} #{n}", st)
  end

  defp comp_bool_flag({:wrd, :u64, op, [{:blen, a}, {:blen, b}]}, st)
       when op in [:eq, :lt, :le] do
    {va, st} = eval_ro(a, :slice, st)
    {vb, st} = eval_ro(b, :slice, st)
    emit_flag_cond("#{piece(va, "L")} #{rel_op(op)} #{piece(vb, "L")}", st)
  end

  defp comp_bool_flag({:wrd, k, op, [a, b]}, st) when op in [:eq, :lt, :le] do
    {oa, st} = comp_cmp_operand(k, a, st)
    {ob, st} = comp_cmp_operand(k, b, st)
    emit_flag_cond("#{oa} #{rel_op(op)} #{ob}", st)
  end

  defp comp_bool_flag({:beq, a, b}, st) do
    st = bin_eq(a, b, "MK-F", st, :slice)
    {"MK-F", st}
  end

  defp comp_bool_flag({:seq, a, b}, st) do
    st = bin_eq(a, b, "MK-F", st, :string)
    {"MK-F", st}
  end

  defp comp_bool_flag(tm, st) do
    {tmp, st} = alloc(:wbool, st)
    st = comp!(tm, tmp, st)
    {tmp, st}
  end

  defp emit_flag_cond(cond_str, st) do
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "IF #{cond_str}",
      "MOVE #{k1} TO MK-F",
      "ELSE",
      "MOVE ZERO TO MK-F",
      "END-IF"
    ]

    {"MK-F", emit(st, lines)}
  end

  defp comp_cmp_operand(k, {:wrd, k, {:lit, k, n}, []}, st) when is_integer(n) do
    cond do
      k == :i64 and n == @half ->
        {"MK-Z", st}

      k == :i64 and n > @half ->
        {"-#{@u64 - n}", st}

      k == :u64 and n >= @half ->
        intern_const(st, :u64, n)

      true ->
        {Integer.to_string(n), st}
    end
  end

  defp comp_cmp_operand(k, tm, st), do: eval_ro(tm, word_lay(k), st)

  defp rel_op(:eq), do: "="
  defp rel_op(:lt), do: "<"
  defp rel_op(:le), do: "<="

  defp flip_rel_op(:eq), do: "="
  defp flip_rel_op(:lt), do: ">"
  defp flip_rel_op(:le), do: ">="

  # -- match ---------------------------------------------------------------

  defp match_on(:nat, place, arms, dest, st) do
    zero = arm!(arms, "zero")
    suc = arm!(arms, "suc")
    [binder] = suc_binders(suc)
    {zlines, st} = isolate(st, st, fn s -> comp!(arm_body(zero), dest, s) end)

    if var_free_in?(binder, arm_body(suc)) do
      {pred, st} = alloc(:nat, st)
      bound = %{st | env: Map.put(st.env, binder, pred), lays: Map.put(st.lays, binder, :nat)}
      {slines, st} = isolate(st, bound, fn s -> comp!(arm_body(suc), dest, s) end)

      emit(
        st,
        ["IF #{place} = 0"] ++
          zlines ++
          ["ELSE", "MOVE #{place} TO #{pred}", "SUBTRACT 1 FROM #{pred}"] ++
          slines ++ ["END-IF"]
      )
    else
      {slines, st} = isolate(st, st, fn s -> comp!(arm_body(suc), dest, s) end)
      emit(st, ["IF #{place} = 0"] ++ zlines ++ ["ELSE"] ++ slines ++ ["END-IF"])
    end
  end

  defp match_on({:opt, pay}, place, arms, dest, st) do
    some = arm!(arms, "wsome")
    none = arm!(arms, "wnone")
    [binder] = suc_binders(some)
    path = piece(place, "P")
    bound = %{st | env: Map.put(st.env, binder, path), lays: Map.put(st.lays, binder, pay)}
    {slines, st} = isolate(st, bound, fn s -> comp!(arm_body(some), dest, s) end)
    {nlines, st} = isolate(st, st, fn s -> comp!(arm_body(none), dest, s) end)

    emit(st, ["IF #{piece(place, "G")} = 1"] ++ slines ++ ["ELSE"] ++ nlines ++ ["END-IF"])
  end

  defp match_on(:bunc, place, arms, dest, st) do
    just = arm!(arms, "just")
    nothing = arm!(arms, "nothing")
    [binder] = suc_binders(just)
    path = piece(place, "P")

    bound = %{
      st
      | env: Map.put(st.env, binder, path),
        lays: Map.put(st.lays, binder, {:pair, :u8, :slice})
    }

    {jlines, st} = isolate(st, bound, fn s -> comp!(arm_body(just), dest, s) end)
    {nlines, st} = isolate(st, st, fn s -> comp!(arm_body(nothing), dest, s) end)

    emit(st, ["IF #{piece(place, "G")} = 1"] ++ jlines ++ ["ELSE"] ++ nlines ++ ["END-IF"])
  end

  defp match_on({:data, _name}, _place, [], dest, st), do: comp!(:abort, dest, st)

  defp match_on({:data, name}, place, arms, dest, st) do
    spec_data = Map.fetch!(st.schema, name)

    # Single-constructor data (Adds, Scan, Dec, Point, ...): no EVALUATE needed.
    case {spec_data.ctors, arms} do
      {[_single], [{:arm, ctor, binders, body}]} ->
        {index, spec} = ctor(st.schema, name, ctor)

        if length(binders) != length(spec.fields) do
          boom("cobol: unsupported in #{st.fun}")
        end

        outer = st

        bound =
          Enum.zip(binders, spec.fields)
          |> Enum.with_index()
          |> Enum.reduce(st, fn {{b, lay}, i}, s ->
            path = piece(place, "C#{index}F#{i}")
            %{s | env: Map.put(s.env, b, path), lays: Map.put(s.lays, b, lay)}
          end)

        st2 = comp!(body, dest, bound)
        %{st2 | env: outer.env, lays: outer.lays, tail: outer.tail}

      _ ->
        {st, rev} =
          Enum.reduce(arms, {st, []}, fn {:arm, ctor, binders, body}, {st, acc} ->
            {index, spec} = ctor(st.schema, name, ctor)

            if length(binders) != length(spec.fields) do
              boom("cobol: unsupported in #{st.fun}")
            end

            bound =
              Enum.zip(binders, spec.fields)
              |> Enum.with_index()
              |> Enum.reduce(st, fn {{b, lay}, i}, s ->
                path = piece(place, "C#{index}F#{i}")
                %{s | env: Map.put(s.env, b, path), lays: Map.put(s.lays, b, lay)}
              end)

            {lines, st} = isolate(st, bound, fn s -> comp!(body, dest, s) end)
            {st, [{index, lines} | acc]}
          end)

        whens =
          rev
          |> Enum.reverse()
          |> Enum.flat_map(fn {index, lines} -> ["WHEN #{index}"] ++ lines end)

        emit(st, ["EVALUATE #{piece(place, "G")}"] ++ whens ++ ["END-EVALUATE"])
    end
  end

  defp match_on(_lay, _place, _arms, _dest, st), do: boom("cobol: unsupported in #{st.fun}")

  defp arm!(arms, name) do
    Enum.find(arms, fn {:arm, n, _, _} -> n == name end) || boom("cobol: unsupported")
  end

  defp arm_body({:arm, _, _, body}), do: body
  defp suc_binders({:arm, _, binders, _}), do: binders

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(:bunc), do: {:u8, :slice}
  defp pair_halves(_), do: boom("cobol: unsupported")

  defp isolate(outer, st, fun) do
    marker = length(st.lines)
    st2 = fun.(st)
    added = st2.lines |> Enum.take(length(st2.lines) - marker) |> Enum.reverse()

    # A scan recorded on one arm is not there on the other arm.
    {added,
     %{
       st2
       | lines: outer.lines,
         env: outer.env,
         lays: outer.lays,
         tail: outer.tail,
         scans: Map.get(outer, :scans, %{})
     }}
  end

  # -- words (native binary, zero MK-D / GMP on hot paths) -----------------

  defp comp_word(k, {:lit, k, n}, [], dest, st) when is_integer(n) and n >= 0 do
    {ls, st} =
      case k do
        :i64 ->
          val = if n < @half, do: n, else: -(@u64 - n)
          move_const(st, :i64, val, dest)

        _ ->
          move_const(st, word_lay(k), n, dest)
      end

    emit(st, ls)
  end

  defp comp_word(_k, true, [], dest, st) do
    {ls, st} = move_const(st, :u8, 1, dest)
    emit(st, ls)
  end

  defp comp_word(_k, false, [], dest, st), do: emit(st, ["MOVE ZERO TO #{dest}"])
  defp comp_word(_k, :none, [], dest, st), do: emit(st, ["MOVE ZERO TO #{piece(dest, "G")}"])

  defp comp_word(_k, :some, [t], dest, st) do
    tail = st.tail
    {k1, st} = intern_const(%{st | tail: false}, :u8, 1)
    st = emit(st, ["MOVE #{k1} TO #{piece(dest, "G")}"])
    st = comp!(t, piece(dest, "P"), st)
    %{st | tail: tail}
  end

  # Literal RHS / LHS fast paths for ADD so cobc emits inline cob_add_u64/u32/u8/s64.
  defp comp_word(k, :add, [a, {:wrd, k, {:lit, k, n}, []}], dest, st)
       when n <= @i32max and k != :i64 do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    lines = maybe_move(ta, dest) ++ if(n == 0, do: [], else: ["ADD #{n} TO #{dest}"])
    emit(st, lines)
  end

  defp comp_word(k, :add, [{:wrd, k, {:lit, k, n}, []}, b], dest, st)
       when n <= @i32max and k != :i64 do
    {tb, st} = eval_ro(b, word_lay(k), %{st | tail: false})
    lines = maybe_move(tb, dest) ++ if(n == 0, do: [], else: ["ADD #{n} TO #{dest}"])
    emit(st, lines)
  end

  # U64 + widened U8 (e.g. addi (muli acc 10) (asU64 (subi c 48))): inline cob_add_u64.
  defp comp_word(:u64, :add, [a, {:wrd, :u64, {:cast, :u64}, [u8_tm]}], dest, st) do
    if lay_of(u8_tm, st) == :u8 do
      {ta, st} = eval_ro(a, :u64, %{st | tail: false})
      {tb, st} = eval_ro(u8_tm, :u8, st)
      emit(st, maybe_move(ta, dest) ++ ["ADD #{tb} TO #{dest}"])
    else
      comp_word_binop(:u64, :add, a, {:wrd, :u64, {:cast, :u64}, [u8_tm]}, dest, st)
    end
  end

  # Literal RHS fast paths for SUB so cobc emits inline cob_sub_u64/u32/u8.
  defp comp_word(:u64, :sub, [a, {:wrd, :u64, {:lit, :u64, n}, []}], dest, st)
       when n <= @i32max do
    {ta, st} = eval_ro(a, :u64, %{st | tail: false})

    if n == 0 do
      emit(st, maybe_move(ta, dest))
    else
      wrap_lines =
        if ta == dest do
          [
            "MOVE MK-U64MAX TO MK-U",
            "SUBTRACT #{n} FROM MK-U",
            "ADD #{ta} TO MK-U",
            "ADD 1 TO MK-U",
            "MOVE MK-U TO #{dest}"
          ]
        else
          [
            "MOVE MK-U64MAX TO #{dest}",
            "SUBTRACT #{n} FROM #{dest}",
            "ADD #{ta} TO #{dest}",
            "ADD 1 TO #{dest}"
          ]
        end

      lines =
        ["IF #{ta} >= #{n}"] ++
          maybe_move(ta, dest) ++
          ["SUBTRACT #{n} FROM #{dest}", "ELSE"] ++
          wrap_lines ++
          ["END-IF"]

      emit(st, lines)
    end
  end

  defp comp_word(k, :sub, [a, {:wrd, k, {:lit, k, n}, []}], dest, st)
       when k in [:u8, :u32] and n <= @i32max do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    lines = maybe_move(ta, dest) ++ if(n == 0, do: [], else: ["SUBTRACT #{n} FROM #{dest}"])
    emit(st, lines)
  end

  # Literal multiplier fast paths (inline shift-add chains, zero GMP).
  defp comp_word(k, :mul, [{:wrd, k, {:lit, k, a}, []}, {:wrd, k, {:lit, k, b}, []}], dest, st)
       when k in [:u8, :u32, :u64] and is_integer(a) and is_integer(b) do
    mod =
      case k do
        :u8 -> 256
        :u32 -> @u32max + 1
        :u64 -> @u64
      end

    {ls, st} = move_const(st, word_lay(k), rem(a * b, mod), dest)
    emit(st, ls)
  end

  defp comp_word(:u64, :mul, [a, {:wrd, :u64, {:lit, :u64, n}, []}], dest, st)
       when n >= 0 and n <= 16_777_216 do
    comp_u64_mul_lit(a, n, dest, st)
  end

  defp comp_word(:u64, :mul, [{:wrd, :u64, {:lit, :u64, n}, []}, b], dest, st)
       when n >= 0 and n <= 16_777_216 do
    comp_u64_mul_lit(b, n, dest, st)
  end

  defp comp_word(:u32, :mul, [a, {:wrd, :u32, {:lit, :u32, n}, []}], dest, st)
       when is_integer(n) and n >= 0 and n <= @u32max do
    comp_small_mul_lit(:u32, a, n, dest, st)
  end

  defp comp_word(:u32, :mul, [{:wrd, :u32, {:lit, :u32, n}, []}, b], dest, st)
       when is_integer(n) and n >= 0 and n <= @u32max do
    comp_small_mul_lit(:u32, b, n, dest, st)
  end

  defp comp_word(:u8, :mul, [a, {:wrd, :u8, {:lit, :u8, n}, []}], dest, st)
       when is_integer(n) and n >= 0 and n <= 255 do
    comp_small_mul_lit(:u8, a, n, dest, st)
  end

  defp comp_word(:u8, :mul, [{:wrd, :u8, {:lit, :u8, n}, []}, b], dest, st)
       when is_integer(n) and n >= 0 and n <= 255 do
    comp_small_mul_lit(:u8, b, n, dest, st)
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:add, :sub, :mul] do
    comp_word_binop(k, op, a, b, dest, st)
  end

  # Unsigned div/rem with literal divisor: zero-GMP stepped loop for small dividends.
  defp comp_word(k, op, [a, {:wrd, k, {:lit, k, d}, []}], dest, st)
       when op in [:div, :rem] and k in [:u8, :u32, :u64] and d <= 100_000 do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {lines, st} = checked_div_rem_lit(op, k, ta, d, dest, st)
    emit(st, lines)
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:cadd, :csub, :cmul, :div, :rem] do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {tb, st} = eval_ro(b, word_lay(k), st)
    {lines, st} = checked_lines(op, k, ta, tb, dest, st)
    emit(st, lines)
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:eq, :lt, :le] do
    {oa, st} = comp_cmp_operand(k, a, %{st | tail: false})
    {ob, st} = comp_cmp_operand(k, b, st)
    {k1, st} = intern_const(st, :u8, 1)

    emit(st, [
      "IF #{oa} #{rel_op(op)} #{ob}",
      "MOVE #{k1} TO #{dest}",
      "ELSE",
      "MOVE ZERO TO #{dest}",
      "END-IF"
    ])
  end

  defp comp_word(k, op, [a, b], dest, st) when op in [:and, :or, :xor] do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {tb, st} = eval_ro(b, word_lay(k), st)
    bit_lines(op, k, ta, tb, dest, st)
  end

  defp comp_word(k, :not, [a], dest, st) do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {lines, st} = not_lines(k, ta, dest, st)
    emit(st, lines)
  end

  defp comp_word(k, op, [a, n], dest, st) when op in [:shl, :shr] do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {tn, st} = eval_ro(n, :nat, st)
    {lines, st} = shift_lines(op, k, ta, tn, dest, st)
    emit(st, lines)
  end

  defp comp_word(k, {:of, k}, [a], dest, st) do
    {ta, st} = eval_ro(a, :nat, %{st | tail: false})
    {lines, st} = cast_from_unsigned(k, ta, dest, st)
    emit(st, lines)
  end

  defp comp_word(k, {:cast, k}, [a], dest, st) do
    slay = lay_of(a, st)

    cond do
      slay == word_lay(k) ->
        comp!(a, dest, st)

      slay == :u8 and k == :u64 ->
        {ta, st} = eval_ro(a, :u8, %{st | tail: false})
        emit(st, ["MOVE ZERO TO #{dest}", "ADD #{ta} TO #{dest}"])

      slay == :u8 and k == :u32 ->
        {ta, st} = eval_ro(a, :u8, %{st | tail: false})
        emit(st, ["MOVE ZERO TO #{dest}", "ADD #{ta} TO #{dest}"])

      true ->
        {ta, st} = eval_ro(a, slay, %{st | tail: false})
        {tu, st} = alloc(:u64, st)
        {to_ls, st} = to_unsigned(slay, ta, tu, st)
        {from_ls, st} = cast_from_unsigned(k, tu, dest, st)
        emit(st, to_ls ++ from_ls)
    end
  end

  defp comp_word(:u64, :ton, [{:blen, s}], dest, st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    emit(st, ["MOVE ZERO TO #{dest}", "ADD #{piece(ss, "L")} TO #{dest}"])
  end

  defp comp_word(k, :ton, [a], dest, st) do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {lines, st} = to_unsigned(k, ta, dest, st)
    emit(st, lines)
  end

  defp comp_word(_k, _op, _args, _dest, st), do: boom("cobol: unsupported in #{st.fun}")

  defp comp_word_binop(k, op, a, b, dest, st) do
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
    {tb, st} = eval_ro(b, word_lay(k), st)
    emit(st, arith_lines(op, k, ta, tb, dest))
  end

  defp maybe_move(src, dst) when src == dst, do: []
  defp maybe_move(src, dst), do: ["MOVE #{src} TO #{dst}"]

  # Endianness-independent 64-bit to 32-bit extraction when 0 <= src <= 2^32 - 1:
  # the unused 32-bit half is zero on both little-endian and big-endian hosts, so
  # MK-U-LO + MK-U-HI equals src without calling cob_move.
  defp u64_to_u32_lines(src, dst) do
    maybe_move(src, "MK-U") ++
      [
        "MOVE MK-U-LO TO #{dst}",
        "ADD MK-U-HI TO #{dst}"
      ]
  end

  defp comp_small_mul_lit(k, a, 0, dest, st) do
    st =
      if pure_no_trap?(a) do
        st
      else
        {_ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})
        st
      end

    emit(st, ["MOVE ZERO TO #{dest}"])
  end

  defp comp_small_mul_lit(_k, a, 1, dest, st) do
    tail = st.tail
    %{comp!(a, dest, %{st | tail: false}) | tail: tail}
  end

  defp comp_small_mul_lit(k, a, n, dest, st) do
    # Modulo 2^32 (U32) and 2^8 (U8) wrapping matches native cob_add_u32/u8
    # across the full domain with no overflow guard or GMP fallback.
    {reg, save_reg} = if k == :u8, do: {"MK-Q", "MK-W"}, else: {"MK-I", "MK-J"}
    {ta, st} = eval_ro(a, word_lay(k), %{st | tail: false})

    lines =
      ["MOVE #{ta} TO #{reg}"] ++
        mul_chain(reg, save_reg, n) ++
        ["MOVE #{reg} TO #{dest}"]

    emit(st, lines)
  end

  defp comp_u64_mul_lit(a, 0, dest, st) do
    st =
      if pure_no_trap?(a) do
        st
      else
        {_ta, st} = eval_ro(a, :u64, %{st | tail: false})
        st
      end

    emit(st, ["MOVE ZERO TO #{dest}"])
  end

  defp comp_u64_mul_lit(a, 1, dest, st) do
    tail = st.tail
    %{comp!(a, dest, %{st | tail: false}) | tail: tail}
  end

  defp comp_u64_mul_lit(a, n, dest, st) do
    {ta, st} = eval_ro(a, :u64, %{st | tail: false})
    {kn, st} = intern_const(st, :u64, n)
    lim = div(@i32max, n)
    chain = mul_chain("MK-I", "MK-J", n)

    lines =
      [
        "IF #{ta} = 0",
        "MOVE ZERO TO #{dest}",
        "ELSE",
        "IF #{ta} = 1",
        "MOVE #{kn} TO #{dest}",
        "ELSE",
        "IF #{ta} <= #{lim}"
      ] ++
        u64_to_u32_lines(ta, "MK-I") ++
        chain ++
        [
          "MOVE ZERO TO #{dest}",
          "ADD MK-I TO #{dest}",
          "ELSE",
          "MOVE #{ta} TO #{dest}",
          "MULTIPLY #{kn} BY #{dest}",
          "END-IF",
          "END-IF",
          "END-IF"
        ]

    emit(st, lines)
  end

  defp mul_chain(reg, save_reg, n) when is_integer(n) and n > 1 do
    [_msb | rest_bits] = Integer.digits(n, 2)

    steps =
      Enum.flat_map(rest_bits, fn
        0 -> ["ADD #{reg} TO #{reg}"]
        1 -> ["ADD #{reg} TO #{reg}", "ADD #{save_reg} TO #{reg}"]
      end)

    if 1 in rest_bits do
      ["MOVE #{reg} TO #{save_reg}" | steps]
    else
      steps
    end
  end

  defp checked_div_rem_lit(_op, _k, _a, 0, dest, st) do
    {["MOVE ZERO TO #{piece(dest, "G")}"], st}
  end

  defp checked_div_rem_lit(:div, _k, a, 1, dest, st) do
    {k1, st} = intern_const(st, :u8, 1)
    {["MOVE #{k1} TO #{piece(dest, "G")}", "MOVE #{a} TO #{piece(dest, "P")}"], st}
  end

  defp checked_div_rem_lit(:rem, _k, _a, 1, dest, st) do
    {k1, st} = intern_const(st, :u8, 1)
    {["MOVE #{k1} TO #{piece(dest, "G")}", "MOVE ZERO TO #{piece(dest, "P")}"], st}
  end

  defp checked_div_rem_lit(op, k, a, d, dest, st) do
    pay = piece(dest, "P")
    {k1, st} = intern_const(st, :u8, 1)

    {reg_r, reg_q, limit} =
      case k do
        :u8 -> {"MK-Q", "MK-W", 256}
        :u32 -> {"MK-I", "MK-J", min(@u32max, d * 10_000)}
        :u64 -> {"MK-U", "MK-V", d * 10_000}
      end

    steps =
      [1000, 100, 10, 1]
      |> Enum.filter(fn mult -> mult * d < limit end)
      |> Enum.flat_map(fn mult ->
        step = mult * d
        q_upd = if op == :div, do: ["ADD #{mult} TO #{reg_q}"], else: []

        [
          "IF #{reg_r} >= #{step}",
          "PERFORM UNTIL #{reg_r} < #{step}",
          "SUBTRACT #{step} FROM #{reg_r}"
        ] ++ q_upd ++ ["END-PERFORM", "END-IF"]
      end)

    fast_init =
      ["MOVE #{a} TO #{reg_r}"] ++ if(op == :div, do: ["MOVE ZERO TO #{reg_q}"], else: [])

    fast_res = if op == :div, do: ["MOVE #{reg_q} TO #{pay}"], else: ["MOVE #{reg_r} TO #{pay}"]

    if k == :u8 do
      lines = ["MOVE #{k1} TO #{piece(dest, "G")}"] ++ fast_init ++ steps ++ fast_res
      {lines, st}
    else
      {kd, st} = intern_const(st, word_lay(k), d)

      fallback =
        case op do
          :div -> ["DIVIDE #{a} BY #{kd} GIVING #{pay}"]
          :rem -> ["DIVIDE #{a} BY #{kd} GIVING MK-U REMAINDER #{pay}"]
        end

      lines =
        [
          "MOVE #{k1} TO #{piece(dest, "G")}",
          "IF #{a} < #{limit}"
        ] ++
          fast_init ++
          steps ++
          fast_res ++
          ["ELSE"] ++
          fallback ++
          ["END-IF"]

      {lines, st}
    end
  end

  defp arith_lines(:add, k, a, b, dest) when b == dest and a != dest do
    arith_lines(:add, k, b, a, dest)
  end

  defp arith_lines(:add, :u64, a, b, dest) do
    [
      "IF #{b} < 2147483648"
    ] ++
      maybe_move(b, "MK-U") ++
      maybe_move(a, dest) ++
      [
        "ADD MK-U-LO TO #{dest}",
        "ADD MK-U-HI TO #{dest}",
        "ELSE"
      ] ++
      maybe_move(a, dest) ++
      [
        "ADD #{b} TO #{dest}",
        "END-IF"
      ]
  end

  defp arith_lines(:add, _k, a, b, dest) do
    maybe_move(a, dest) ++ ["ADD #{b} TO #{dest}"]
  end

  defp arith_lines(:sub, :u64, a, b, dest) do
    {prep, b_op} =
      if b == dest do
        {["MOVE #{b} TO MK-U"], "MK-U"}
      else
        {[], b}
      end

    wrap_lines =
      if a == dest do
        [
          "MOVE MK-U64MAX TO MK-V",
          "SUBTRACT #{b_op} FROM MK-V",
          "ADD #{a} TO MK-V",
          "ADD 1 TO MK-V",
          "MOVE MK-V TO #{dest}"
        ]
      else
        [
          "MOVE MK-U64MAX TO #{dest}",
          "SUBTRACT #{b_op} FROM #{dest}",
          "ADD #{a} TO #{dest}",
          "ADD 1 TO #{dest}"
        ]
      end

    prep ++
      [
        "IF #{a} >= #{b_op}",
        "IF #{b_op} < 2147483648"
      ] ++
      maybe_move(b_op, "MK-U") ++
      maybe_move(a, dest) ++
      [
        "SUBTRACT MK-U-LO FROM #{dest}",
        "SUBTRACT MK-U-HI FROM #{dest}",
        "ELSE"
      ] ++
      maybe_move(a, dest) ++
      [
        "SUBTRACT #{b_op} FROM #{dest}",
        "END-IF",
        "ELSE"
      ] ++
      wrap_lines ++
      ["END-IF"]
  end

  defp arith_lines(:sub, k, a, b, dest) when b == dest and a != dest do
    scratch = if k == :i64, do: "MK-S", else: "MK-I"
    ["MOVE #{b} TO #{scratch}", "MOVE #{a} TO #{dest}", "SUBTRACT #{scratch} FROM #{dest}"]
  end

  defp arith_lines(:sub, _k, a, b, dest) do
    maybe_move(a, dest) ++ ["SUBTRACT #{b} FROM #{dest}"]
  end

  defp arith_lines(:mul, k, a, b, dest) when b == dest and a != dest do
    arith_lines(:mul, k, b, a, dest)
  end

  defp arith_lines(:mul, :u64, a, b, dest) do
    [
      "IF #{a} = 0 OR #{b} = 0",
      "MOVE ZERO TO #{dest}",
      "ELSE",
      "IF #{a} = 1",
      "MOVE #{b} TO #{dest}",
      "ELSE",
      "IF #{b} = 1",
      "MOVE #{a} TO #{dest}",
      "ELSE",
      "IF #{a} <= 64 AND #{b} < 33554432"
    ] ++
      u64_to_u32_lines(a, "MK-J") ++
      u64_to_u32_lines(b, "MK-I") ++
      [
        "MOVE ZERO TO #{dest}",
        "PERFORM MK-J TIMES",
        "ADD MK-I TO #{dest}",
        "END-PERFORM",
        "ELSE",
        "IF #{b} <= 64 AND #{a} < 33554432"
      ] ++
      u64_to_u32_lines(b, "MK-J") ++
      u64_to_u32_lines(a, "MK-I") ++
      [
        "MOVE ZERO TO #{dest}",
        "PERFORM MK-J TIMES",
        "ADD MK-I TO #{dest}",
        "END-PERFORM",
        "ELSE"
      ] ++
      maybe_move(a, dest) ++
      [
        "MULTIPLY #{b} BY #{dest}",
        "END-IF",
        "END-IF",
        "END-IF",
        "END-IF",
        "END-IF"
      ]
  end

  defp arith_lines(:mul, _k, a, b, dest) do
    maybe_move(a, dest) ++ ["MULTIPLY #{b} BY #{dest}"]
  end

  defp checked_lines(:cadd, k, a, b, dest, st) when k != :i64 do
    pay = piece(dest, "P")
    {k1, st} = intern_const(st, :u8, 1)

    {a_op, b_op} = if b == pay and a != pay, do: {b, a}, else: {a, b}

    lines =
      if a_op == pay do
        scratch =
          case k do
            :u8 -> "MK-Q"
            :u32 -> "MK-I"
            _ -> "MK-U"
          end

        [
          "MOVE #{a_op} TO #{scratch}",
          "ADD #{b_op} TO #{pay}",
          "IF #{pay} < #{scratch}",
          "MOVE ZERO TO #{piece(dest, "G")}",
          "ELSE",
          "MOVE #{k1} TO #{piece(dest, "G")}",
          "END-IF"
        ]
      else
        [
          "MOVE #{a_op} TO #{pay}",
          "ADD #{b_op} TO #{pay}",
          "IF #{pay} < #{a_op}",
          "MOVE ZERO TO #{piece(dest, "G")}",
          "ELSE",
          "MOVE #{k1} TO #{piece(dest, "G")}",
          "END-IF"
        ]
      end

    {lines, st}
  end

  defp checked_lines(op, k, a, b, dest, st) when op in [:cadd, :csub, :cmul] do
    pay = piece(dest, "P")
    good = arith_lines(arith_op(op), k, a, b, pay)
    {test, st} = checked_test(op, k, a, b, st)
    {k1, st} = intern_const(st, :u8, 1)

    lines =
      ["MOVE ZERO TO #{piece(dest, "G")}"] ++
        test ++
        ["MOVE #{k1} TO #{piece(dest, "G")}"] ++
        good ++
        ["END-IF"]

    {lines, st}
  end

  defp checked_lines(op, k, a, b, dest, st) when op in [:div, :rem] do
    pay = piece(dest, "P")
    {k1, st} = intern_const(st, :u8, 1)
    zero = ["IF #{b} = 0", "MOVE ZERO TO #{piece(dest, "G")}", "ELSE"]

    bad_i64 =
      if k == :i64 do
        ["IF #{a} = MK-Z AND #{b} = -1", "MOVE ZERO TO #{piece(dest, "G")}", "ELSE"]
      else
        []
      end

    calc =
      case op do
        :div ->
          ["DIVIDE #{a} BY #{b} GIVING #{pay}"]

        :rem ->
          quot = if k == :i64, do: "MK-S", else: "MK-U"
          ["DIVIDE #{a} BY #{b} GIVING #{quot} REMAINDER #{pay}"]
      end

    close = List.duplicate("END-IF", if(k == :i64, do: 2, else: 1))

    lines =
      ["MOVE ZERO TO #{piece(dest, "G")}"] ++
        zero ++
        bad_i64 ++
        ["MOVE #{k1} TO #{piece(dest, "G")}"] ++
        calc ++
        close

    {lines, st}
  end

  defp arith_op(:cadd), do: :add
  defp arith_op(:csub), do: :sub
  defp arith_op(:cmul), do: :mul

  # Native 64-bit signed overflow checks without MK-D PIC S9(38) or COMPUTE.
  defp checked_test(:cadd, :i64, a, b, st) do
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "MOVE #{k1} TO MK-F",
      "IF #{b} > 0",
      "MOVE MK-I64MAX TO MK-S",
      "SUBTRACT #{b} FROM MK-S",
      "IF #{a} > MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "IF #{b} < 0",
      "MOVE MK-Z TO MK-S",
      "SUBTRACT #{b} FROM MK-S",
      "IF #{a} < MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]

    {lines, st}
  end

  defp checked_test(:csub, :i64, a, b, st) do
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "MOVE #{k1} TO MK-F",
      "IF #{b} < 0",
      "MOVE MK-I64MAX TO MK-S",
      "ADD #{b} TO MK-S",
      "IF #{a} > MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "IF #{b} > 0",
      "MOVE MK-Z TO MK-S",
      "ADD #{b} TO MK-S",
      "IF #{a} < MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]

    {lines, st}
  end

  defp checked_test(:cmul, :i64, a, b, st) do
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "MOVE #{k1} TO MK-F",
      "IF #{a} = 0 OR #{b} = 0",
      "CONTINUE",
      "ELSE",
      "IF #{a} = MK-Z",
      "IF #{b} NOT = 1",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "IF #{b} = MK-Z",
      "IF #{a} NOT = 1",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "IF #{a} > 0",
      "IF #{b} > 0",
      "DIVIDE MK-I64MAX BY #{a} GIVING MK-S",
      "IF #{b} > MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "DIVIDE MK-Z BY #{a} GIVING MK-S",
      "IF #{b} < MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "END-IF",
      "ELSE",
      "IF #{b} > 0",
      "DIVIDE MK-Z BY #{b} GIVING MK-S",
      "IF #{a} < MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "ELSE",
      "MOVE ZERO TO MK-S",
      "SUBTRACT #{a} FROM MK-S",
      "DIVIDE MK-I64MAX BY MK-S GIVING MK-S",
      "MOVE ZERO TO MK-S2",
      "SUBTRACT #{b} FROM MK-S2",
      "IF MK-S2 > MK-S",
      "MOVE ZERO TO MK-F",
      "END-IF",
      "END-IF",
      "END-IF",
      "END-IF",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]

    {lines, st}
  end

  defp checked_test(:csub, _k, a, b, st) do
    {["IF #{a} >= #{b}"], st}
  end

  defp checked_test(:cmul, k, a, b, st) do
    max_u = max_unsigned_lit(k)
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "IF #{a} = 0",
      "MOVE #{k1} TO MK-F",
      "ELSE",
      "DIVIDE #{max_u} BY #{a} GIVING MK-U",
      "IF #{b} > MK-U",
      "MOVE ZERO TO MK-F",
      "ELSE",
      "MOVE #{k1} TO MK-F",
      "END-IF",
      "END-IF",
      "IF MK-F = 1"
    ]

    {lines, st}
  end

  defp not_lines(:i64, src, dest, st) do
    {km1, st} = intern_const(st, :i64, -1)

    if src == dest do
      {["MOVE #{src} TO MK-S", "MOVE #{km1} TO #{dest}", "SUBTRACT MK-S FROM #{dest}"], st}
    else
      {["MOVE #{km1} TO #{dest}", "SUBTRACT #{src} FROM #{dest}"], st}
    end
  end

  defp not_lines(:u8, src, dest, st) do
    {km, st} = intern_const(st, :u8, 255)

    if src == dest do
      {["MOVE #{src} TO MK-Q", "MOVE #{km} TO #{dest}", "SUBTRACT MK-Q FROM #{dest}"], st}
    else
      {["MOVE #{km} TO #{dest}", "SUBTRACT #{src} FROM #{dest}"], st}
    end
  end

  defp not_lines(:u32, src, dest, st) do
    {km, st} = intern_const(st, :u32, @u32max)

    if src == dest do
      {["MOVE #{src} TO MK-I", "MOVE #{km} TO #{dest}", "SUBTRACT MK-I FROM #{dest}"], st}
    else
      {["MOVE #{km} TO #{dest}", "SUBTRACT #{src} FROM #{dest}"], st}
    end
  end

  defp not_lines(:u64, src, dest, st) do
    if src == dest do
      {["MOVE #{src} TO MK-U", "MOVE MK-U64MAX TO #{dest}", "SUBTRACT MK-U FROM #{dest}"], st}
    else
      {["MOVE MK-U64MAX TO #{dest}", "SUBTRACT #{src} FROM #{dest}"], st}
    end
  end

  defp bit_lines(op, k, a, b, dest, st) do
    code = %{and: 1, or: 2, xor: 3}[op]
    width = bits(k)
    st = %{st | need_bit: true}
    src_k = if k == :i64, do: :i64, else: :u64
    {pa, st} = to_unsigned(src_k, a, "MK-U", st)
    {pb, st} = to_unsigned(src_k, b, "MK-V", st)
    {kc, st} = intern_const(st, :u8, code)
    {kw, st} = intern_const(st, :u8, width)

    call = [
      "MOVE #{kc} TO MK-Q",
      "MOVE #{kw} TO MK-W",
      "CALL \"MURO-BITOP\" USING BY REFERENCE MK-Q MK-W MK-U MK-V MK-T"
    ]

    {done, st} =
      if k == :i64 do
        from_unsigned("MK-T", dest, st)
      else
        {["MOVE MK-T TO #{dest}"], st}
      end

    emit(st, pa ++ pb ++ call ++ done)
  end

  defp shift_lines(:shl, k, src, amt, dest, st) do
    width = bits(k)
    {prep, amt_op} = if amt == dest, do: {["MOVE #{amt} TO MK-U"], "MK-U"}, else: {[], amt}

    lines =
      prep ++
        [
          "IF #{amt_op} >= #{width}",
          "MOVE ZERO TO #{dest}",
          "ELSE"
        ] ++
        maybe_move(src, dest) ++
        [
          "PERFORM #{amt_op} TIMES",
          "ADD #{dest} TO #{dest}",
          "END-PERFORM",
          "END-IF"
        ]

    {lines, st}
  end

  # Native signed arithmetic right shift without MK-D or FUNCTION INTEGER-PART.
  defp shift_lines(:shr, :i64, src, amt, dest, st) do
    {km1, st} = intern_const(st, :i64, -1)
    {prep, amt_op} = if amt == dest, do: {["MOVE #{amt} TO MK-U"], "MK-U"}, else: {[], amt}

    lines =
      prep ++
        [
          "IF #{amt_op} >= 64",
          "IF #{src} < 0",
          "MOVE #{km1} TO #{dest}",
          "ELSE",
          "MOVE ZERO TO #{dest}",
          "END-IF",
          "ELSE"
        ] ++
        maybe_move(src, dest) ++
        [
          "PERFORM #{amt_op} TIMES",
          "IF #{dest} < 0",
          "DIVIDE #{dest} BY 2 GIVING #{dest} REMAINDER MK-S",
          "IF MK-S NOT = 0",
          "SUBTRACT 1 FROM #{dest}",
          "END-IF",
          "ELSE",
          "DIVIDE #{dest} BY 2 GIVING #{dest}",
          "END-IF",
          "END-PERFORM",
          "END-IF"
        ]

    {lines, st}
  end

  defp shift_lines(:shr, k, src, amt, dest, st) do
    width = bits(k)
    {prep, amt_op} = if amt == dest, do: {["MOVE #{amt} TO MK-U"], "MK-U"}, else: {[], amt}

    lines =
      prep ++
        [
          "IF #{amt_op} >= #{width}",
          "MOVE ZERO TO #{dest}",
          "ELSE"
        ] ++
        maybe_move(src, dest) ++
        [
          "PERFORM #{amt_op} TIMES",
          "DIVIDE #{dest} BY 2 GIVING #{dest}",
          "END-PERFORM",
          "END-IF"
        ]

    {lines, st}
  end

  defp cast_from_unsigned(:i64, src, dest, st), do: from_unsigned(src, dest, st)
  defp cast_from_unsigned(_k, src, dest, st), do: {maybe_move(src, dest), st}

  # Native i64 -> u64 two's-complement bit reinterpretation without MK-D.
  defp to_unsigned(:i64, src, dest, st) do
    lines = [
      "IF #{src} < 0",
      "IF #{src} = MK-Z",
      "MOVE MK-HALF TO #{dest}",
      "ELSE",
      "MOVE #{src} TO MK-S",
      "ADD MK-I64MAX TO MK-S",
      "ADD 1 TO MK-S",
      "MOVE MK-S TO #{dest}",
      "ADD MK-HALF TO #{dest}",
      "END-IF",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "END-IF"
    ]

    {lines, st}
  end

  defp to_unsigned(:u8, src, dest, st) do
    {["MOVE ZERO TO #{dest}", "ADD #{src} TO #{dest}"], st}
  end

  defp to_unsigned(_k, src, dest, st), do: {maybe_move(src, dest), st}

  # Native u64 -> i64 two's-complement bit reinterpretation without MK-D.
  defp from_unsigned(src, dest, st) do
    lines = [
      "IF #{src} >= MK-HALF",
      "IF #{src} = MK-HALF",
      "MOVE MK-Z TO #{dest}",
      "ELSE",
      "MOVE #{src} TO MK-U",
      "SUBTRACT MK-HALF FROM MK-U",
      "MOVE MK-U TO #{dest}",
      "SUBTRACT MK-I64MAX FROM #{dest}",
      "SUBTRACT 1 FROM #{dest}",
      "END-IF",
      "ELSE",
      "MOVE #{src} TO #{dest}",
      "END-IF"
    ]

    {lines, st}
  end

  defp max_unsigned_lit(:u8), do: "255"
  defp max_unsigned_lit(:u32), do: Integer.to_string(@u32max)
  defp max_unsigned_lit(:u64), do: Integer.to_string(@u64max)

  defp bits(:u8), do: 8
  defp bits(:u32), do: 32
  defp bits(:u64), do: 64
  defp bits(:i64), do: 64

  # -- bytes and strings ---------------------------------------------------

  defp emit_blob(dest, <<>>, cps, st) do
    lines =
      ["MOVE ZERO TO #{piece(dest, "L")}"] ++
        if(cps == nil, do: [], else: ["MOVE ZERO TO #{piece(dest, "C")}"])

    emit(st, lines)
  end

  defp emit_blob(dest, bin, cps, %{views?: true} = st) do
    len = byte_size(bin)
    {lit, st} = intern_lit(st, bin)
    {k1, st} = intern_const(st, :u32, 1)
    {kl, st} = intern_const(st, :u32, len)

    base = [
      "SET #{piece(dest, "P")} TO ADDRESS OF #{lit}",
      "MOVE #{k1} TO #{piece(dest, "O")}",
      "MOVE #{kl} TO #{piece(dest, "L")}"
    ]

    {c_lines, st} =
      if cps == nil, do: {[], st}, else: move_const(st, :u32, cps, piece(dest, "C"))

    emit(%{st | need_views: true}, base ++ c_lines)
  end

  defp emit_blob(dest, bin, cps, st) do
    len = byte_size(bin)
    {lit, st} = intern_lit(st, bin)
    {l_lines, st} = move_const(st, :u32, len, piece(dest, "L"))

    {c_lines, st} =
      if cps == nil, do: {[], st}, else: move_const(st, :u32, cps, piece(dest, "C"))

    copy = ["MOVE #{lit} TO #{piece(dest, "B")}(1:#{len})"]
    emit(st, l_lines ++ c_lines ++ copy)
  end

  defp emit_blob_ext(ext, <<>>, cps, st) do
    lines =
      ["MOVE ZERO TO #{piece(ext, "L")}"] ++
        if(cps == nil, do: [], else: ["MOVE ZERO TO #{piece(ext, "C")}"])

    emit(st, lines)
  end

  defp emit_blob_ext(ext, bin, cps, st) do
    len = byte_size(bin)
    {lit, st} = intern_lit(st, bin)
    {l_lines, st} = move_const(st, :u32, len, piece(ext, "L"))

    {c_lines, st} =
      if cps == nil, do: {[], st}, else: move_const(st, :u32, cps, piece(ext, "C"))

    emit(st, l_lines ++ c_lines ++ ["MOVE #{lit} TO #{piece(ext, "B")}(1:#{len})"])
  end

  defp flatten_cat({:bcat, a, b}, :slice), do: flatten_cat(a, :slice) ++ flatten_cat(b, :slice)
  defp flatten_cat({:scat, a, b}, :string), do: flatten_cat(a, :string) ++ flatten_cat(b, :string)
  defp flatten_cat({:byt, ""}, :slice), do: []
  defp flatten_cat({:str, ""}, :string), do: []
  defp flatten_cat(other, _kind), do: [other]

  defp bin_cat(tm, dest, st, kind) do
    parts = flatten_cat(tm, kind)

    case parts do
      [] ->
        emit_blob(dest, "", if(kind == :string, do: 0, else: nil), st)

      [single] ->
        comp!(single, dest, st)

      _ ->
        bin_cat_parts(parts, dest, st, kind)
    end
  end

  defp eval_cat_items(parts, kind, st) do
    tail = st.tail

    {rev, st} =
      Enum.reduce(parts, {[], %{st | tail: false}}, fn part, {acc, st} ->
        case extract_lit(part, kind) do
          bin when is_binary(bin) ->
            len = byte_size(bin)
            if len > @cap, do: boom("cobol: slice literal exceeds #{@cap}")

            if len == 0 do
              {acc, st}
            else
              {lit, st} = intern_lit(st, bin)
              cps = if kind == :string, do: Muro.Print.scalar_count(bin), else: 0
              {[{:lit, lit, len, cps} | acc], st}
            end

          nil ->
            {p, st} = eval_ro(part, kind, st)
            {[{:dyn, p} | acc], st}
        end
      end)

    {Enum.reverse(rev), %{st | tail: tail}}
  end

  defp cat_stats(items) do
    const_len =
      Enum.reduce(items, 0, fn
        {:lit, _, len, _}, acc -> acc + len
        {:dyn, _}, acc -> acc
      end)

    const_cps =
      Enum.reduce(items, 0, fn
        {:lit, _, _, cps}, acc -> acc + cps
        {:dyn, _}, acc -> acc
      end)

    dyn_places = for {:dyn, p} <- items, do: p
    {const_len, const_cps, dyn_places}
  end

  defp arena_copy_items(items) do
    Enum.flat_map(items, fn
      {:lit, lit, len, _cps} ->
        [
          "MOVE #{lit} TO MK-ARENA(MK-ARENA-POS:#{len})",
          "ADD #{len} TO MK-ARENA-POS"
        ]

      {:dyn, p} ->
        pl = piece(p, "L")

        [
          "IF #{pl} > 0",
          "SET ADDRESS OF MK-VA TO #{piece(p, "P")}",
          "MOVE MK-VA(#{piece(p, "O")}:#{pl}) TO MK-ARENA(MK-ARENA-POS:#{pl})",
          "ADD #{pl} TO MK-ARENA-POS",
          "END-IF"
        ]
    end)
  end

  defp copy_items_to_buf(items, dst_buf, src_kind, st) do
    total = length(items)

    {rev_lines, _mode, st} =
      items
      |> Enum.with_index(1)
      |> Enum.reduce({[], {:const, 1}, st}, fn {item, idx}, {acc, mode, st} ->
        last? = idx == total

        case {item, mode} do
          {{:lit, lit, len, _cps}, {:const, pos}} ->
            line = "MOVE #{lit} TO #{dst_buf}(#{pos}:#{len})"
            {[line | acc], {:const, pos + len}, st}

          {{:dyn, _p}, {:const, pos}} when pos > @cap ->
            # Leading literals already filled @cap; MK-I <= @cap guarantees this slice is empty.
            {acc, {:const, pos}, st}

          {{:dyn, p}, {:const, pos}} when last? ->
            {copy, st} = copy_dyn_to_buf(p, dst_buf, pos, src_kind, false, st)
            {Enum.reverse(copy) ++ acc, :done, st}

          {{:dyn, p}, {:const, pos}} ->
            {init_j, st} = move_const(st, :u32, pos, "MK-J")
            {copy, st} = copy_dyn_to_buf(p, dst_buf, "MK-J", src_kind, true, st)
            {Enum.reverse(init_j ++ copy) ++ acc, :var, st}

          {{:lit, lit, len, _cps}, :var} ->
            ls =
              ["MOVE #{lit} TO #{dst_buf}(MK-J:#{len})"] ++
                if(last?, do: [], else: ["ADD #{len} TO MK-J"])

            {Enum.reverse(ls) ++ acc, :var, st}

          {{:dyn, p}, :var} ->
            {copy, st} = copy_dyn_to_buf(p, dst_buf, "MK-J", src_kind, not last?, st)
            {Enum.reverse(copy) ++ acc, :var, st}
        end
      end)

    {Enum.reverse(rev_lines), st}
  end

  defp copy_dyn_to_buf(p, dst_buf, off, :view, bump_j?, st) do
    pl = piece(p, "L")

    ls =
      [
        "IF #{pl} > 0",
        "SET ADDRESS OF MK-VA TO #{piece(p, "P")}",
        "MOVE MK-VA(#{piece(p, "O")}:#{pl}) TO #{dst_buf}(#{off}:#{pl})"
      ] ++
        if(bump_j?, do: ["ADD #{pl} TO MK-J"], else: []) ++
        ["END-IF"]

    {ls, %{st | need_views: true}}
  end

  defp copy_dyn_to_buf(p, dst_buf, off, :buf, bump_j?, st) do
    pl = piece(p, "L")
    pb = piece(p, "B")

    ls =
      [
        "IF #{pl} > 0",
        "MOVE #{pb}(1:#{pl}) TO #{dst_buf}(#{off}:#{pl})"
      ] ++
        if(bump_j?, do: ["ADD #{pl} TO MK-J"], else: []) ++
        ["END-IF"]

    {ls, st}
  end

  defp bin_cat_direct(tm, dest, %{ext: ext, kind: kind} = dext, st) do
    parts = flatten_cat(tm, kind)

    case parts do
      [] ->
        emit_blob_ext(ext, "", if(kind == :string, do: 0, else: nil), st)

      [single] ->
        comp!(single, dest, st)

      _ ->
        bin_cat_direct_parts(parts, dext, st)
    end
  end

  defp bin_cat_direct_parts(
         parts,
         %{ext: ext, kind: kind, has_slice_params?: has_slice_params?} = dext,
         st
       ) do
    tail = st.tail
    {items, st} = eval_cat_items(parts, kind, %{st | direct_ext: nil, tail: false})
    st = %{st | direct_ext: dext, tail: tail}
    {const_len, const_cps, dyn_places} = cat_stats(items)
    eb = piece(ext, "B")
    el = piece(ext, "L")

    cond do
      const_len > @cap ->
        emit(st, ["PERFORM MURO-TRAP"])

      dyn_places == [] ->
        {copy_lines, st} = copy_items_to_buf(items, eb, :view, st)
        {l_lines, st} = move_const(st, :u32, const_len, el)

        {c_lines, st} =
          if kind == :string, do: move_const(st, :u32, const_cps, piece(ext, "C")), else: {[], st}

        emit(st, copy_lines ++ l_lines ++ c_lines)

      true ->
        [first | rest] = dyn_places

        sum_lines =
          ["MOVE #{piece(first, "L")} TO MK-I"] ++
            Enum.map(rest, &"ADD #{piece(&1, "L")} TO MK-I") ++
            if(const_len > 0, do: ["ADD #{const_len} TO MK-I"], else: []) ++
            [
              "IF MK-I > #{@cap}",
              "PERFORM MURO-TRAP",
              "END-IF"
            ]

        c_sum_lines =
          if kind == :string do
            ["MOVE #{piece(first, "C")} TO MK-C"] ++
              Enum.map(rest, &"ADD #{piece(&1, "C")} TO MK-C") ++
              if(const_cps > 0, do: ["ADD #{const_cps} TO MK-C"], else: [])
          else
            []
          end

        c_zero_lines = if kind == :string, do: ["MOVE ZERO TO #{piece(ext, "C")}"], else: []
        c_store_lines = if kind == :string, do: ["MOVE MK-C TO #{piece(ext, "C")}"], else: []

        {body_ls, st} =
          if has_slice_params? do
            {k1, st} = intern_const(st, :u8, 1)
            {copy_ls, st} = copy_items_to_buf(items, "MK-VB", :view, st)

            [first_cond | rest_conds] =
              Enum.map(dyn_places, fn p ->
                "(#{piece(p, "L")} > 0 AND #{piece(p, "PR")} = MK-RET-PR)"
              end)

            alias_if = ["IF " <> first_cond] ++ Enum.map(rest_conds, &("    OR " <> &1))

            ls =
              c_sum_lines ++
                ["SET MK-RET-P TO ADDRESS OF #{eb}"] ++
                alias_if ++
                [
                  "SET ADDRESS OF MK-VB TO ADDRESS OF MK-OUT-TMP",
                  "MOVE #{k1} TO MK-F",
                  "ELSE",
                  "SET ADDRESS OF MK-VB TO MK-RET-P",
                  "MOVE ZERO TO MK-F",
                  "END-IF"
                ] ++
                copy_ls ++
                [
                  "IF MK-F NOT = 0",
                  "MOVE MK-OUT-TMP(1:MK-I) TO #{eb}(1:MK-I)",
                  "END-IF",
                  "MOVE MK-I TO #{el}"
                ] ++
                c_store_lines

            {ls, %{st | need_ret_ptr?: true, need_views: true}}
          else
            {direct_ls, st} = copy_items_to_buf(items, eb, :view, st)
            ls = c_sum_lines ++ direct_ls ++ ["MOVE MK-I TO #{el}"] ++ c_store_lines
            {ls, st}
          end

        wrapped =
          if const_len > 0 do
            body_ls
          else
            ["IF MK-I = 0", "MOVE ZERO TO #{el}"] ++
              c_zero_lines ++ ["ELSE"] ++ body_ls ++ ["END-IF"]
          end

        emit(st, sum_lines ++ wrapped)
    end
  end

  defp bin_cat_parts(parts, dest, %{views?: true} = st, kind) do
    {items, st} = eval_cat_items(parts, kind, st)
    {const_len, const_cps, dyn_places} = cat_stats(items)

    cond do
      const_len > @cap ->
        emit(st, ["PERFORM MURO-TRAP"])

      match?([{:dyn, _}, {:dyn, _}], items) ->
        [{:dyn, ta}, {:dyn, tb}] = items
        bin_cat_two_views(ta, tb, dest, st, kind)

      match?([{:lit, _, _, _}, {:dyn, _}], items) or match?([{:dyn, _}, {:lit, _, _, _}], items) ->
        bin_cat_lit_and_view(items, dest, st, kind)

      dyn_places == [] ->
        {l_lines, st} = move_const(st, :u32, const_len, piece(dest, "L"))

        {c_lines, st} =
          if kind == :string,
            do: move_const(st, :u32, const_cps, piece(dest, "C")),
            else: {[], st}

        lines =
          [
            "MOVE MK-ARENA-POS TO MK-J",
            "ADD #{const_len} TO MK-J",
            "IF MK-J > #{st.arena_cap}",
            "PERFORM MURO-TRAP",
            "END-IF",
            "MOVE MK-ARENA-POS TO MK-E"
          ] ++
            arena_copy_items(items) ++
            [
              "SET #{piece(dest, "P")} TO MK-ARENA-P",
              "MOVE MK-E TO #{piece(dest, "O")}"
            ] ++
            l_lines ++
            c_lines

        emit(%{st | need_views: true, need_arena: true}, lines)

      true ->
        [first | rest] = dyn_places

        sum_lines =
          ["MOVE #{piece(first, "L")} TO MK-I"] ++
            Enum.map(rest, &"ADD #{piece(&1, "L")} TO MK-I") ++
            if(const_len > 0, do: ["ADD #{const_len} TO MK-I"], else: []) ++
            [
              "IF MK-I > #{@cap}",
              "PERFORM MURO-TRAP",
              "END-IF"
            ]

        c_sum_lines =
          if kind == :string do
            ["MOVE #{piece(first, "C")} TO MK-C"] ++
              Enum.map(rest, &"ADD #{piece(&1, "C")} TO MK-C") ++
              if(const_cps > 0, do: ["ADD #{const_cps} TO MK-C"], else: [])
          else
            []
          end

        c_zero_lines =
          if kind == :string, do: ["MOVE ZERO TO #{piece(dest, "C")}"], else: []

        c_store_lines =
          if kind == :string, do: ["MOVE MK-C TO #{piece(dest, "C")}"], else: []

        copy_body =
          [
            "MOVE MK-ARENA-POS TO MK-J",
            "ADD MK-I TO MK-J",
            "IF MK-J > #{st.arena_cap}",
            "PERFORM MURO-TRAP",
            "END-IF",
            "MOVE MK-ARENA-POS TO MK-E"
          ] ++
            c_sum_lines ++
            arena_copy_items(items) ++
            [
              "SET #{piece(dest, "P")} TO MK-ARENA-P",
              "MOVE MK-E TO #{piece(dest, "O")}",
              "MOVE MK-I TO #{piece(dest, "L")}"
            ] ++
            c_store_lines

        alloc_and_copy =
          if const_len > 0 do
            copy_body
          else
            ["IF MK-I = 0", "MOVE ZERO TO #{piece(dest, "L")}"] ++
              c_zero_lines ++ ["ELSE"] ++ copy_body ++ ["END-IF"]
          end

        emit(%{st | need_views: true, need_arena: true}, sum_lines ++ alloc_and_copy)
    end
  end

  defp bin_cat_parts(parts, dest, st, kind) do
    {items, st} = eval_cat_items(parts, kind, st)
    {const_len, const_cps, dyn_places} = cat_stats(items)
    db = piece(dest, "B")
    dl = piece(dest, "L")

    cond do
      const_len > @cap ->
        emit(st, ["PERFORM MURO-TRAP"])

      dyn_places == [] ->
        {l_lines, st} = move_const(st, :u32, const_len, dl)

        {c_lines, st} =
          if kind == :string,
            do: move_const(st, :u32, const_cps, piece(dest, "C")),
            else: {[], st}

        {copy_lines, st} = copy_items_to_buf(items, db, :buf, st)
        emit(st, l_lines ++ c_lines ++ copy_lines)

      true ->
        [first | rest] = dyn_places

        sum_lines =
          ["MOVE #{piece(first, "L")} TO MK-I"] ++
            Enum.map(rest, &"ADD #{piece(&1, "L")} TO MK-I") ++
            if(const_len > 0, do: ["ADD #{const_len} TO MK-I"], else: []) ++
            ["IF MK-I > #{@cap}", "PERFORM MURO-TRAP", "END-IF", "MOVE MK-I TO #{dl}"]

        c_lines =
          if kind == :string do
            ["MOVE #{piece(first, "C")} TO #{piece(dest, "C")}"] ++
              Enum.map(rest, &"ADD #{piece(&1, "C")} TO #{piece(dest, "C")}") ++
              if(const_cps > 0, do: ["ADD #{const_cps} TO #{piece(dest, "C")}"], else: [])
          else
            []
          end

        {copy_lines, st} = copy_items_to_buf(items, db, :buf, st)
        emit(st, sum_lines ++ c_lines ++ copy_lines)
    end
  end

  defp bin_cat_lit_and_view(items, dest, st, kind) do
    {{:lit, lit, len, cps}, {:dyn, dyn}} =
      case items do
        [{:lit, _, _, _} = l, {:dyn, _} = d] -> {l, d}
        [{:dyn, _} = d, {:lit, _, _, _} = l] -> {l, d}
      end

    dl = piece(dyn, "L")
    {k1, st} = intern_const(st, :u32, 1)
    {klen, st} = intern_const(st, :u32, len)

    {lit_c_lines, st} =
      if kind == :string, do: move_const(st, :u32, cps, piece(dest, "C")), else: {[], st}

    c_sum_lines =
      if kind == :string do
        ["MOVE #{piece(dyn, "C")} TO MK-C"] ++
          if(cps > 0, do: ["ADD #{cps} TO MK-C"], else: [])
      else
        []
      end

    c_store_lines = if kind == :string, do: ["MOVE MK-C TO #{piece(dest, "C")}"], else: []

    copy_lines =
      Enum.flat_map(items, fn
        {:lit, l, n, _} ->
          [
            "MOVE #{l} TO MK-ARENA(MK-ARENA-POS:#{n})",
            "ADD #{n} TO MK-ARENA-POS"
          ]

        {:dyn, p} ->
          pl = piece(p, "L")

          [
            "SET ADDRESS OF MK-VA TO #{piece(p, "P")}",
            "MOVE MK-VA(#{piece(p, "O")}:#{pl}) TO MK-ARENA(MK-ARENA-POS:#{pl})",
            "ADD #{pl} TO MK-ARENA-POS"
          ]
      end)

    lines =
      [
        "MOVE #{dl} TO MK-I",
        "ADD #{len} TO MK-I",
        "IF MK-I > #{@cap}",
        "PERFORM MURO-TRAP",
        "END-IF",
        "IF #{dl} = 0",
        "SET #{piece(dest, "P")} TO ADDRESS OF #{lit}",
        "MOVE #{k1} TO #{piece(dest, "O")}",
        "MOVE #{klen} TO #{piece(dest, "L")}"
      ] ++
        lit_c_lines ++
        [
          "ELSE",
          "MOVE MK-ARENA-POS TO MK-J",
          "ADD MK-I TO MK-J",
          "IF MK-J > #{st.arena_cap}",
          "PERFORM MURO-TRAP",
          "END-IF",
          "MOVE MK-ARENA-POS TO MK-E"
        ] ++
        c_sum_lines ++
        copy_lines ++
        [
          "SET #{piece(dest, "P")} TO MK-ARENA-P",
          "MOVE MK-E TO #{piece(dest, "O")}",
          "MOVE MK-I TO #{piece(dest, "L")}"
        ] ++
        c_store_lines ++
        ["END-IF"]

    emit(%{st | need_views: true, need_arena: true}, lines)
  end

  defp bin_cat_two_views(ta, tb, dest, st, kind) do
    al = piece(ta, "L")
    bl = piece(tb, "L")

    c_sum_lines =
      if kind == :string do
        [
          "MOVE #{piece(ta, "C")} TO MK-C",
          "ADD #{piece(tb, "C")} TO MK-C"
        ]
      else
        []
      end

    c_store_lines =
      if kind == :string do
        ["MOVE MK-C TO #{piece(dest, "C")}"]
      else
        []
      end

    move_tb = if tb == dest, do: ["CONTINUE"], else: ["MOVE #{tb} TO #{dest}"]
    move_ta = if ta == dest, do: ["CONTINUE"], else: ["MOVE #{ta} TO #{dest}"]

    lines =
      [
        "MOVE #{al} TO MK-I",
        "ADD #{bl} TO MK-I",
        "IF MK-I > #{@cap}",
        "PERFORM MURO-TRAP",
        "END-IF",
        "IF #{al} = 0"
      ] ++
        move_tb ++
        [
          "ELSE",
          "IF #{bl} = 0"
        ] ++
        move_ta ++
        [
          "ELSE",
          "MOVE MK-ARENA-POS TO MK-J",
          "ADD MK-I TO MK-J",
          "IF MK-J > #{st.arena_cap}",
          "PERFORM MURO-TRAP",
          "END-IF",
          "MOVE MK-ARENA-POS TO MK-E"
        ] ++
        c_sum_lines ++
        [
          "SET ADDRESS OF MK-VA TO #{piece(ta, "P")}",
          "MOVE MK-VA(#{piece(ta, "O")}:#{al}) TO MK-ARENA(MK-ARENA-POS:#{al})",
          "ADD #{al} TO MK-ARENA-POS",
          "SET ADDRESS OF MK-VB TO #{piece(tb, "P")}",
          "MOVE MK-VB(#{piece(tb, "O")}:#{bl}) TO MK-ARENA(MK-ARENA-POS:#{bl})",
          "ADD #{bl} TO MK-ARENA-POS",
          "SET #{piece(dest, "P")} TO MK-ARENA-P",
          "MOVE MK-E TO #{piece(dest, "O")}",
          "MOVE MK-I TO #{piece(dest, "L")}"
        ] ++
        c_store_lines ++
        ["END-IF", "END-IF"]

    emit(%{st | need_views: true, need_arena: true}, lines)
  end

  defp comp_call(name, args, dest, st) do
    fun = Map.get(st.known, name) || boom("cobol: unsupported in #{st.fun}")
    lays = Enum.map(fun.params, &Muro.IR.param_lay/1)

    if length(lays) != length(args) do
      boom("cobol: unsupported in #{st.fun}")
    end

    cond do
      st.tail and st.tco_mode == :self and name == st.fun ->
        {:ok, comp_self_tco_call(args, st)}

      st.tail and st.tco_mode == :mutual and Map.has_key?(st.scc_peers, name) ->
        {:ok, comp_mutual_tco_call(name, args, st)}

      Map.has_key?(st.internal_funs, name) ->
        tail_goto? =
          st.tail and dest == Map.get(st, :tail_dest) and
            MapSet.member?(Map.get(st, :tail_goto_callees, MapSet.new()), name)

        {:ok, comp_internal_perform_call(name, args, dest, st, false, tail_goto?)}

      true ->
        {:ok, comp_external_call(fun, args, lays, dest, st)}
    end
  end

  defp bin_eq(a, b, dest, st, :slice) do
    case prefix_pair(a, b) do
      {s, bin} -> emit_prefix_test(s, bin, dest, st)
      nil -> bin_eq_dispatch(a, b, dest, st, :slice)
    end
  end

  defp bin_eq(a, b, dest, st, kind), do: bin_eq_dispatch(a, b, dest, st, kind)

  # sliceEq (slice s 0 (sliceLen lit)) lit, the inlined shape of starts-with.
  defp prefix_pair(
         {:bsub, s, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, {:byt, bin}}},
         {:byt, bin}
       )
       when is_binary(bin),
       do: {s, bin}

  defp prefix_pair(
         {:byt, bin},
         {:bsub, s, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, {:byt, bin}}}
       )
       when is_binary(bin),
       do: {s, bin}

  defp prefix_pair(_, _), do: nil

  defp prefix_fn?(name, st) do
    case Map.get(st.known, name) do
      %{params: [p1, p2], ret: :wbool, body: body} ->
        s = Muro.IR.param_name(p1)
        p = Muro.IR.param_name(p2)

        Muro.IR.param_lay(p1) == :slice and Muro.IR.param_lay(p2) == :slice and
          prefix_body?(body, s, p)

      _ ->
        false
    end
  end

  defp prefix_body?(
         {:match, {:wrd, :u64, :le, [{:blen, {:var, p}}, {:blen, {:var, s}}]}, arms},
         s,
         p
       ) do
    with {:arm, "wtrue", [], eq_expr} <- Enum.find(arms, &match?({:arm, "wtrue", [], _}, &1)),
         {:arm, "wfalse", [], {:wrd, :u8, false, []}} <-
           Enum.find(arms, &match?({:arm, "wfalse", [], _}, &1)) do
      prefix_eq?(eq_expr, s, p)
    else
      _ -> false
    end
  end

  defp prefix_body?(_, _, _), do: false

  defp prefix_eq?(
         {:beq, {:bsub, {:var, s}, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, {:var, p}}},
          {:var, p}},
         s,
         p
       ),
       do: true

  defp prefix_eq?(
         {:beq, {:var, p},
          {:bsub, {:var, s}, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, {:var, p}}}},
         s,
         p
       ),
       do: true

  defp prefix_eq?(_, _, _), do: false

  defp emit_prefix_test(s, bin, dest, st) do
    len = byte_size(bin)
    {k1, st} = intern_const(st, :u8, 1)

    if len == 0 do
      {_sv, st} = eval_ro(s, :slice, %{st | tail: false})
      emit(st, ["MOVE #{k1} TO #{dest}"])
    else
      {sv, st} = eval_ro(s, :slice, %{st | tail: false})
      {lit, st} = intern_lit(st, bin)
      sl = piece(sv, "L")

      # IS RECURSIVE programs use the external buffer layout (length plus
      # PIC X), which has no view pointer or offset and no MK-VA.
      {compare, st} =
        if Map.get(st, :views?, true) do
          {[
             "SET ADDRESS OF MK-VA TO #{piece(sv, "P")}",
             "IF MK-VA(#{piece(sv, "O")}:#{len}) = #{lit}"
           ], %{st | need_views: true}}
        else
          {["IF #{piece(sv, "B")}(1:#{len}) = #{lit}"], st}
        end

      lines =
        ["MOVE ZERO TO #{dest}", "IF #{sl} >= #{len}"] ++
          compare ++
          ["MOVE #{k1} TO #{dest}", "END-IF", "END-IF"]

      emit(st, lines)
    end
  end

  defp emit_eq_ci_lit(expr, bin, dest, st) do
    {sv, st} = eval_ro(expr, :slice, %{st | tail: false})
    {k1, st} = intern_const(st, :u8, 1)
    len = byte_size(bin)
    sl = piece(sv, "L")

    if len == 0 do
      emit(st, [
        "IF #{sl} = 0",
        "MOVE #{k1} TO #{dest}",
        "ELSE",
        "MOVE ZERO TO #{dest}",
        "END-IF"
      ])
    else
      {head, st} =
        if Map.get(st, :views?, true) do
          {["SET ADDRESS OF MK-VA TO #{piece(sv, "P")}"], %{st | need_views: true}}
        else
          {[], st}
        end

      ifs =
        bin
        |> :binary.bin_to_list()
        |> Enum.with_index()
        |> Enum.map(fn {byte, off} ->
          "IF #{eq_ci_cond(eq_ci_ref(sv, off, st), lower_ascii(byte))}"
        end)

      lines =
        ["MOVE ZERO TO #{dest}", "IF #{sl} = #{len}"] ++
          head ++ ifs ++ ["MOVE #{k1} TO #{dest}"] ++ List.duplicate("END-IF", len) ++ ["END-IF"]

      emit(st, lines)
    end
  end

  defp eq_ci_ref(sv, 0, %{views?: true}), do: "MK-VA(#{piece(sv, "O")}:1)"
  defp eq_ci_ref(sv, off, %{views?: true}), do: "MK-VA(#{piece(sv, "O")} + #{off}:1)"
  defp eq_ci_ref(sv, off, _st), do: "#{piece(sv, "B")}(#{off + 1}:1)"

  defp eq_ci_cond(ref, target) when target >= 97 and target <= 122 do
    up = target - 32
    "(#{ref} = X\"#{hex_byte(target)}\" OR #{ref} = X\"#{hex_byte(up)}\")"
  end

  defp eq_ci_cond(ref, target), do: "#{ref} = X\"#{hex_byte(target)}\""

  defp hex_byte(n), do: n |> Integer.to_string(16) |> String.pad_leading(2, "0")

  defp bin_eq_dispatch(a, b, dest, st, kind) do
    case {extract_lit(a, kind), extract_lit(b, kind)} do
      {bin, nil} when is_binary(bin) ->
        bin_eq_lit(b, bin, dest, st, kind)

      {nil, bin} when is_binary(bin) ->
        bin_eq_lit(a, bin, dest, st, kind)

      {ba, bb} when is_binary(ba) and is_binary(bb) ->
        if ba == bb do
          {ls, st} = move_const(st, :u8, 1, dest)
          emit(st, ls)
        else
          emit(st, ["MOVE ZERO TO #{dest}"])
        end

      {nil, nil} ->
        bin_eq_general(a, b, dest, st, kind)
    end
  end

  defp extract_lit({:byt, bin}, :slice), do: bin
  defp extract_lit({:str, bin}, :string), do: bin
  defp extract_lit(_, _), do: nil

  defp bin_eq_lit(expr, <<>>, dest, st, kind) do
    {sv, st} = eval_ro(expr, kind, %{st | tail: false})
    {k1, st} = intern_const(st, :u8, 1)

    emit(st, [
      "IF #{piece(sv, "L")} = 0",
      "MOVE #{k1} TO #{dest}",
      "ELSE",
      "MOVE ZERO TO #{dest}",
      "END-IF"
    ])
  end

  defp bin_eq_lit(expr, bin, dest, %{views?: true} = st, kind) do
    len = byte_size(bin)
    {sv, st} = eval_ro(expr, kind, %{st | tail: false})
    {lit, st} = intern_lit(st, bin)
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "MOVE ZERO TO #{dest}",
      "IF #{piece(sv, "L")} = #{len}",
      "SET ADDRESS OF MK-VA TO #{piece(sv, "P")}",
      "IF MK-VA(#{piece(sv, "O")}:#{len}) = #{lit}",
      "MOVE #{k1} TO #{dest}",
      "END-IF",
      "END-IF"
    ]

    emit(%{st | need_views: true}, lines)
  end

  defp bin_eq_lit(expr, bin, dest, st, kind) do
    len = byte_size(bin)
    {sv, st} = eval_ro(expr, kind, %{st | tail: false})
    {lit, st} = intern_lit(st, bin)
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "MOVE ZERO TO #{dest}",
      "IF #{piece(sv, "L")} = #{len}",
      "IF #{piece(sv, "B")}(1:#{len}) = #{lit}",
      "MOVE #{k1} TO #{dest}",
      "END-IF",
      "END-IF"
    ]

    emit(st, lines)
  end

  defp bin_eq_general(a, b, dest, %{views?: true} = st, kind) do
    {ta, st} = eval_ro(a, kind, %{st | tail: false})
    {tb, st} = eval_ro(b, kind, st)
    {k1, st} = intern_const(st, :u8, 1)
    al = piece(ta, "L")
    bl = piece(tb, "L")

    lines = [
      "MOVE ZERO TO #{dest}",
      "IF #{al} = #{bl}",
      "IF #{al} = 0",
      "MOVE #{k1} TO #{dest}",
      "ELSE",
      "SET ADDRESS OF MK-VA TO #{piece(ta, "P")}",
      "SET ADDRESS OF MK-VB TO #{piece(tb, "P")}",
      "IF MK-VA(#{piece(ta, "O")}:#{al}) = MK-VB(#{piece(tb, "O")}:#{bl})",
      "MOVE #{k1} TO #{dest}",
      "END-IF",
      "END-IF",
      "END-IF"
    ]

    emit(%{st | need_views: true}, lines)
  end

  defp bin_eq_general(a, b, dest, st, kind) do
    {ta, st} = eval_ro(a, kind, %{st | tail: false})
    {tb, st} = eval_ro(b, kind, st)
    {k1, st} = intern_const(st, :u8, 1)
    al = piece(ta, "L")
    bl = piece(tb, "L")
    ab = piece(ta, "B")
    bb = piece(tb, "B")

    lines = [
      "MOVE ZERO TO #{dest}",
      "IF #{al} = #{bl}",
      "IF #{al} = 0",
      "MOVE #{k1} TO #{dest}",
      "ELSE",
      "IF #{ab}(1:#{al}) = #{bb}(1:#{bl})",
      "MOVE #{k1} TO #{dest}",
      "END-IF",
      "END-IF",
      "END-IF"
    ]

    emit(st, lines)
  end

  # Zero-copy slice view arithmetic for bsub.
  defp comp_bsub(
         s,
         {:wrd, :u64, {:lit, :u64, off_n}, []},
         {:wrd, :u64, :sub, [{:blen, s2}, {:wrd, :u64, {:lit, :u64, k}, []}]},
         dest,
         %{views?: true} = st
       )
       when s == s2 and off_n <= k and k <= @cap do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")

    off_adj = if off_n == 0, do: [], else: ["ADD #{off_n} TO #{piece(dest, "O")}"]
    len_adj = if k == 0, do: [], else: ["SUBTRACT #{k} FROM #{piece(dest, "L")}"]

    lines =
      [
        "IF #{sl} < #{k}",
        "MOVE ZERO TO #{piece(dest, "L")}",
        "ELSE",
        "SET #{piece(dest, "P")} TO #{sp}",
        "MOVE #{so} TO #{piece(dest, "O")}"
      ] ++
        off_adj ++
        ["MOVE #{sl} TO #{piece(dest, "L")}"] ++
        len_adj ++
        ["END-IF"]

    emit(%{st | need_views: true}, lines)
  end

  defp comp_bsub(s, {:wrd, :u64, {:lit, :u64, 0}, []}, {:blen, p}, dest, %{views?: true} = st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {pp, st} = eval_ro(p, :slice, st)

    lines = [
      "IF #{piece(pp, "L")} > #{piece(ss, "L")}",
      "MOVE ZERO TO #{piece(dest, "L")}",
      "ELSE",
      "SET #{piece(dest, "P")} TO #{piece(ss, "P")}",
      "MOVE #{piece(ss, "O")} TO #{piece(dest, "O")}",
      "MOVE #{piece(pp, "L")} TO #{piece(dest, "L")}",
      "END-IF"
    ]

    emit(%{st | need_views: true}, lines)
  end

  defp comp_bsub(s, off, len, dest, %{views?: true} = st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {oo, st} = eval_ro(off, :u64, st)
    {ll, st} = eval_ro(len, :u64, st)
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")

    lines =
      [
        "IF #{oo} > #{sl}",
        "MOVE ZERO TO #{piece(dest, "L")}",
        "ELSE"
      ] ++
        u64_to_u32_lines(oo, "MK-I") ++
        [
          "MOVE #{sl} TO MK-J",
          "SUBTRACT MK-I FROM MK-J",
          "IF #{ll} > MK-J",
          "MOVE ZERO TO #{piece(dest, "L")}",
          "ELSE"
        ] ++
        u64_to_u32_lines(ll, piece(dest, "L")) ++
        [
          "SET #{piece(dest, "P")} TO #{sp}",
          "MOVE #{so} TO #{piece(dest, "O")}",
          "ADD MK-I TO #{piece(dest, "O")}",
          "END-IF",
          "END-IF"
        ]

    emit(%{st | need_views: true}, lines)
  end

  defp comp_bsub(s, off, len, dest, st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {oo, st} = eval_ro(off, :u64, st)
    {ll, st} = eval_ro(len, :u64, st)
    sl = piece(ss, "L")
    sb = piece(ss, "B")
    dl = piece(dest, "L")
    db = piece(dest, "B")

    lines =
      [
        "IF #{oo} > #{sl}",
        "MOVE ZERO TO #{dl}",
        "ELSE"
      ] ++
        u64_to_u32_lines(oo, "MK-J") ++
        [
          "MOVE #{sl} TO MK-I",
          "SUBTRACT MK-J FROM MK-I",
          "IF #{ll} > MK-I",
          "MOVE ZERO TO #{dl}",
          "ELSE"
        ] ++
        u64_to_u32_lines(ll, dl) ++
        [
          "IF #{dl} > 0",
          "ADD 1 TO MK-J",
          "MOVE #{sb}(MK-J:#{dl}) TO #{db}(1:#{dl})",
          "END-IF",
          "END-IF",
          "END-IF"
        ]

    emit(st, lines)
  end

  defp comp_bget(s, i, dest, st) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    {k1, st} = intern_const(st, :u8, 1)
    sl = piece(ss, "L")

    case i do
      {:wrd, :u64, {:lit, :u64, 0}, []} ->
        load =
          if st.views? do
            [
              "SET ADDRESS OF MK-VA TO #{piece(ss, "P")}",
              "MOVE MK-VA(#{piece(ss, "O")}:1) TO MK-X"
            ]
          else
            ["MOVE #{piece(ss, "B")}(1:1) TO MK-X"]
          end

        emit(
          %{st | need_views: st.need_views or st.views?},
          ["IF #{sl} > 0"] ++
            load ++
            [
              "MOVE #{k1} TO #{piece(dest, "G")}",
              "MOVE MK-N TO #{piece(dest, "P")}",
              "ELSE",
              "MOVE ZERO TO #{piece(dest, "G")}",
              "END-IF"
            ]
        )

      _ ->
        {ii, st} = eval_ro(i, :u64, st)

        load =
          if st.views? do
            [
              "SET ADDRESS OF MK-VA TO #{piece(ss, "P")}",
              "MOVE MK-VA(#{piece(ss, "O")} + #{ii}:1) TO MK-X"
            ]
          else
            ["MOVE #{piece(ss, "B")}(#{ii} + 1:1) TO MK-X"]
          end

        emit(
          %{st | need_views: st.need_views or st.views?},
          ["IF #{ii} < #{sl}"] ++
            load ++
            [
              "MOVE #{k1} TO #{piece(dest, "G")}",
              "MOVE MK-N TO #{piece(dest, "P")}",
              "ELSE",
              "MOVE ZERO TO #{piece(dest, "G")}",
              "END-IF"
            ]
        )
    end
  end

  defp emit_fused_bget(ss, {:wrd, :u64, {:lit, :u64, 0}, []}, bvar, slines, nlines, st) do
    sl = piece(ss, "L")

    load =
      if st.views? do
        ["SET ADDRESS OF MK-VA TO #{piece(ss, "P")}", "MOVE MK-VA(#{piece(ss, "O")}:1) TO MK-X"]
      else
        ["MOVE #{piece(ss, "B")}(1:1) TO MK-X"]
      end

    emit(
      %{st | need_views: st.need_views or st.views?},
      ["IF #{sl} > 0"] ++
        load ++ ["MOVE MK-N TO #{bvar}"] ++ slines ++ ["ELSE"] ++ nlines ++ ["END-IF"]
    )
  end

  defp emit_fused_bget(
         ss,
         {:wrd, :u64, :sub, [{:blen, {:var, vname}}, {:wrd, :u64, {:lit, :u64, 1}, []}]},
         bvar,
         slines,
         nlines,
         st
       )
       when is_map_key(st.env, vname) and :erlang.map_get(vname, st.env) == ss do
    sl = piece(ss, "L")

    load =
      if st.views? do
        [
          "MOVE #{piece(ss, "O")} TO MK-I",
          "ADD #{sl} TO MK-I",
          "SUBTRACT 1 FROM MK-I",
          "SET ADDRESS OF MK-VA TO #{piece(ss, "P")}",
          "MOVE MK-VA(MK-I:1) TO MK-X"
        ]
      else
        ["MOVE #{piece(ss, "B")}(#{sl}:1) TO MK-X"]
      end

    emit(
      %{st | need_views: st.need_views or st.views?},
      ["IF #{sl} > 0"] ++
        load ++ ["MOVE MK-N TO #{bvar}"] ++ slines ++ ["ELSE"] ++ nlines ++ ["END-IF"]
    )
  end

  defp emit_fused_bget(ss, i, bvar, slines, nlines, st) do
    {ii, st} = eval_ro(i, :u64, %{st | tail: false})
    sl = piece(ss, "L")

    load =
      if st.views? do
        [
          "SET ADDRESS OF MK-VA TO #{piece(ss, "P")}",
          "MOVE MK-VA(#{piece(ss, "O")} + #{ii}:1) TO MK-X"
        ]
      else
        ["MOVE #{piece(ss, "B")}(#{ii} + 1:1) TO MK-X"]
      end

    emit(
      %{st | need_views: st.need_views or st.views?},
      ["IF #{ii} < #{sl}"] ++
        load ++ ["MOVE MK-N TO #{bvar}"] ++ slines ++ ["ELSE"] ++ nlines ++ ["END-IF"]
    )
  end

  defp lit_byte({:wrd, :u8, {:lit, :u8, n}, []}) when n >= 0 and n <= 255, do: {:ok, n}
  defp lit_byte(_), do: :error

  defp split_memchr(s, byte, dest, st, which) do
    case reusable_scan(s, byte, st) do
      {rec, src} ->
        st = reuse_scan(rec, src, dest, st, which)
        # The bytes after the delimiter are not the until slice.
        if which == :aft, do: forget_scans(st, dest), else: st

      nil ->
        emit_memchr(s, byte, dest, st, which)
    end
  end

  defp reusable_scan({:var, v}, byte, st) do
    case Map.get(st.env, v) do
      nil ->
        nil

      place ->
        case Map.get(scans_of(st), {slice_root(place), byte}) do
          nil -> nil
          rec -> {rec, place}
        end
    end
  end

  defp reusable_scan(_, _, _), do: nil

  defp reuse_scan({:slice, prev}, _src, dest, st, :til) do
    emit(st, move_lines(prev, dest, :slice, st))
  end

  defp reuse_scan({:off, u}, src, dest, st, :til) do
    emit(%{st | need_views: true}, [
      "SET #{piece(dest, "P")} TO #{piece(src, "P")}",
      "MOVE #{piece(src, "O")} TO #{piece(dest, "O")}",
      "MOVE #{u} TO #{piece(dest, "L")}"
    ])
  end

  defp reuse_scan(rec, src, dest, st, :aft) do
    {ul, st} = snapshot_ulen(until_len_ref(rec), dest, st)
    dl = piece(dest, "L")
    sl = piece(src, "L")

    emit(%{st | need_views: true}, [
      "IF #{ul} >= #{sl}",
      "MOVE ZERO TO #{dl}",
      "ELSE",
      "SET #{piece(dest, "P")} TO #{piece(src, "P")}",
      "MOVE #{piece(src, "O")} TO #{piece(dest, "O")}",
      "ADD #{ul} TO #{piece(dest, "O")}",
      "ADD 1 TO #{piece(dest, "O")}",
      "MOVE #{sl} TO #{dl}",
      "SUBTRACT #{ul} FROM #{dl}",
      "SUBTRACT 1 FROM #{dl}",
      "END-IF"
    ])
  end

  # The until length lives in the slot this after slice is about to overwrite.
  defp snapshot_ulen(ul, dest, st) do
    if ul == piece(dest, "L") or String.starts_with?(ul, dest <> "-") do
      {tmp, st} = alloc(:u32, st)
      {tmp, emit(st, ["MOVE #{ul} TO #{tmp}"])}
    else
      {ul, st}
    end
  end

  defp until_len_ref({:slice, prev}), do: piece(prev, "L")
  defp until_len_ref({:off, u}), do: u

  defp emit_memchr(s, byte, dest, st, which) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    owned_dest? = caller_owned_place?(dest, st)
    can_cache? = scan_var?(s) and not same_slice?(ss, dest)

    save? =
      can_cache? and dup_scan?(s, byte, st) and
        (which == :aft or (which == :til and not owned_dest?))

    {u, st} = if save?, do: alloc(:u32, st), else: {nil, st}
    # GnuCOBOL 3.1.2 (Ubuntu noble) compiles CALL RETURNING a pointer
    # inside a paragraph to C that uses `temptr` it never declares.
    # Scan the based buffer instead. The saved offset is the bytes
    # before the delimiter, or the whole length when it is missing.
    st = emit(%{st | need_views: true}, memchr_lines(ss, dest, byte, which, u))

    cond do
      save? ->
        put_scan(st, ss, byte, {:off, u})

      which == :til and can_cache? and owned_dest? ->
        put_scan(st, ss, byte, {:slice, dest})

      true ->
        st
    end
  end

  defp memchr_lines(ss, dest, byte, which, u) do
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")
    dl = piece(dest, "L")
    hex = byte |> Integer.to_string(16) |> String.pad_leading(2, "0")
    lit = "X\"#{hex}\""

    scan = view_scan_lines(sp, so, sl, lit)

    save_pre =
      if u != nil and which == :aft,
        do: ["MOVE MK-I TO #{u}", "SUBTRACT #{so} FROM #{u}"],
        else: []

    save_post =
      if u != nil and which == :til,
        do: ["MOVE #{dl} TO #{u}"],
        else: []

    finish =
      case which do
        :til ->
          [
            "SET #{piece(dest, "P")} TO #{sp}",
            "MOVE #{so} TO #{piece(dest, "O")}",
            "MOVE MK-I TO #{dl}",
            "SUBTRACT #{so} FROM #{dl}"
          ]

        :aft ->
          [
            "IF MK-I >= MK-E",
            "MOVE ZERO TO #{dl}",
            "ELSE",
            "ADD 1 TO MK-I",
            "SET #{piece(dest, "P")} TO #{sp}",
            "MOVE MK-I TO #{piece(dest, "O")}",
            "MOVE MK-E TO #{dl}",
            "SUBTRACT MK-I FROM #{dl}",
            "END-IF"
          ]
      end

    save_empty = if u, do: ["MOVE ZERO TO #{u}"], else: []

    ["IF #{sl} = 0"] ++
      save_empty ++
      ["MOVE ZERO TO #{dl}", "ELSE"] ++
      scan ++
      save_pre ++
      finish ++
      save_post ++
      ["END-IF"]
  end

  defp emit_ws_trim(src, dest, st) do
    sl = piece(src, "L")
    so = piece(src, "O")
    sp = piece(src, "P")
    dl = piece(dest, "L")
    dp = piece(dest, "P")
    d_o = piece(dest, "O")

    # Space, tab, and CR. A line feed is not trimmed.
    ws =
      "MK-VA(MK-I:1) NOT = X\"20\" AND MK-VA(MK-I:1) NOT = X\"09\" AND MK-VA(MK-I:1) NOT = X\"0D\""

    ws_end =
      "MK-VA(MK-E - 1:1) NOT = X\"20\" AND MK-VA(MK-E - 1:1) NOT = X\"09\" AND MK-VA(MK-E - 1:1) NOT = X\"0D\""

    emit(%{st | need_views: true}, [
      "IF #{sl} = 0",
      "SET #{dp} TO #{sp}",
      "MOVE #{so} TO #{d_o}",
      "MOVE ZERO TO #{dl}",
      "ELSE",
      "SET ADDRESS OF MK-VA TO #{sp}",
      "MOVE #{so} TO MK-I",
      "MOVE #{so} TO MK-E",
      "ADD #{sl} TO MK-E",
      "PERFORM UNTIL MK-I >= MK-E OR (#{ws})",
      "ADD 1 TO MK-I",
      "END-PERFORM",
      "PERFORM UNTIL MK-E <= MK-I OR (#{ws_end})",
      "SUBTRACT 1 FROM MK-E",
      "END-PERFORM",
      "SET #{dp} TO #{sp}",
      "IF MK-I >= MK-E",
      "MOVE #{so} TO #{d_o}",
      "MOVE ZERO TO #{dl}",
      "ELSE",
      "MOVE MK-I TO #{d_o}",
      "MOVE MK-E TO #{dl}",
      "SUBTRACT MK-I FROM #{dl}",
      "END-IF",
      "END-IF"
    ])
  end

  defp scan_var?({:var, _}), do: true
  defp scan_var?(_), do: false

  defp dup_scan?({:var, v}, byte, st) do
    MapSet.member?(Map.get(st, :dup_scans, MapSet.new()), {v, byte})
  end

  defp put_scan(st, src, byte, rec) do
    %{st | scans: Map.put(scans_of(st), {slice_root(src), byte}, rec)}
  end

  defp scans_of(st), do: Map.get(st, :scans, %{})

  defp forget_scans(st, dest) do
    scans =
      scans_of(st)
      |> Map.reject(fn {{src, _byte}, rec} -> scan_conflicts?(src, rec, dest) end)

    %{st | scans: scans}
  end

  defp forget_param_scans(st, slots) do
    Enum.reduce(slots, st, fn ps, acc -> forget_scans(acc, ps.slot) end)
  end

  defp forget_callee_scans(%{tmp_prefix: ""} = st), do: st

  defp forget_callee_scans(st) do
    scans =
      scans_of(st)
      |> Map.filter(fn {{src, _byte}, rec} ->
        caller_owned_place?(src, st) and caller_owned_scan_rec?(rec, st)
      end)

    %{st | scans: scans}
  end

  defp caller_owned_scan_rec?({:slice, place}, st), do: caller_owned_place?(place, st)
  defp caller_owned_scan_rec?({:off, u}, st), do: caller_owned_place?(u, st)

  defp caller_owned_place?(_place, %{tmp_prefix: ""}), do: true

  defp caller_owned_place?(place, %{tmp_prefix: prefix}),
    do: String.starts_with?(place, prefix)

  defp scan_conflicts?(src, {:slice, place}, dest) do
    same_place_root?(src, dest) or same_place_root?(place, dest)
  end

  defp scan_conflicts?(src, {:off, u}, dest) do
    same_place_root?(src, dest) or same_place_root?(u, dest)
  end

  defp same_slice?(a, b), do: slice_root(a) == slice_root(b)

  defp slice_root(name) do
    cond do
      String.ends_with?(name, "-PR") -> String.replace_suffix(name, "-PR", "")
      String.ends_with?(name, "-P") -> String.replace_suffix(name, "-P", "")
      String.ends_with?(name, "-O") -> String.replace_suffix(name, "-O", "")
      String.ends_with?(name, "-L") -> String.replace_suffix(name, "-L", "")
      String.ends_with?(name, "-B") -> String.replace_suffix(name, "-B", "")
      String.ends_with?(name, "-C") -> String.replace_suffix(name, "-C", "")
      String.ends_with?(name, "-G") -> String.replace_suffix(name, "-G", "")
      true -> name
    end
  end

  defp dup_scan_keys(tm) do
    count_scan_vars(tm, %{})
    |> Enum.flat_map(fn {k, n} -> if n >= 2, do: [k], else: [] end)
    |> MapSet.new()
  end

  defp count_scan_vars({:btil, {:var, v}, b} = t, acc), do: walk_scan(t, bump_scan(acc, v, b))
  defp count_scan_vars({:baft, {:var, v}, b} = t, acc), do: walk_scan(t, bump_scan(acc, v, b))
  defp count_scan_vars(t, acc), do: walk_scan(t, acc)

  defp walk_scan(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &count_scan_vars/2)
  end

  defp walk_scan(t, acc) when is_list(t), do: Enum.reduce(t, acc, &count_scan_vars/2)
  defp walk_scan(_, acc), do: acc

  defp bump_scan(acc, v, b) do
    case lit_byte(b) do
      {:ok, n} -> Map.update(acc, {v, n}, 1, &(&1 + 1))
      :error -> acc
    end
  end

  # count_scan_vars on a btil walks its children through walk_scan, which
  # calls count_scan_vars again. The node itself was already bumped, and the
  # children are not the same node, so the key is counted once.
  defp split_lines(s, b, dest, %{views?: true} = st, which) do
    case lit_byte(b) do
      {:ok, n} -> split_memchr(s, n, dest, st, which)
      :error -> split_loop_views(s, b, dest, st, which)
    end
  end

  defp split_lines(s, b, dest, st, which) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    sl = piece(ss, "L")
    sb = piece(ss, "B")
    dl = piece(dest, "L")
    db = piece(dest, "B")
    {k1, st} = intern_const(st, :u32, 1)

    {prep_byte, cmp_rhs, st} =
      case b do
        {:wrd, :u8, {:lit, :u8, n}, []} when n >= 0 and n <= 255 ->
          hex = n |> Integer.to_string(16) |> String.pad_leading(2, "0")
          {[], "X\"#{hex}\"", st}

        _ ->
          {bb, st} = eval_ro(b, :u8, st)
          {["MOVE #{bb} TO MK-N"], "MK-X", st}
      end

    scan =
      prep_byte ++
        [
          "MOVE #{k1} TO MK-I",
          "PERFORM UNTIL MK-I > #{sl} OR #{sb}(MK-I:1) = #{cmp_rhs}",
          "ADD 1 TO MK-I",
          "END-PERFORM"
        ]

    copy =
      case which do
        :til ->
          [
            "SUBTRACT 1 FROM MK-I",
            "MOVE MK-I TO #{dl}",
            "IF MK-I > 0",
            "MOVE #{sb}(1:MK-I) TO #{db}(1:MK-I)",
            "END-IF"
          ]

        :aft ->
          [
            "IF MK-I > #{sl}",
            "MOVE ZERO TO #{dl}",
            "ELSE",
            "MOVE #{sl} TO MK-J",
            "SUBTRACT MK-I FROM MK-J",
            "ADD 1 TO MK-I",
            "MOVE MK-J TO #{dl}",
            "IF MK-J > 0",
            "MOVE #{sb}(MK-I:MK-J) TO #{db}(1:MK-J)",
            "END-IF",
            "END-IF"
          ]
      end

    emit(st, scan ++ copy)
  end

  defp split_loop_views(s, b, dest, st, which) do
    {ss, st} = eval_ro(s, :slice, %{st | tail: false})
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")

    {prep_byte, cmp_rhs, st} =
      case b do
        {:wrd, :u8, {:lit, :u8, n}, []} when n >= 0 and n <= 255 ->
          hex = n |> Integer.to_string(16) |> String.pad_leading(2, "0")
          {[], "X\"#{hex}\"", st}

        _ ->
          {bb, st} = eval_ro(b, :u8, st)
          {["MOVE #{bb} TO MK-N"], "MK-X", st}
      end

    scan = prep_byte ++ view_scan_lines(sp, so, sl, cmp_rhs)

    finish =
      case which do
        :til ->
          [
            "SET #{piece(dest, "P")} TO #{sp}",
            "MOVE #{so} TO #{piece(dest, "O")}",
            "MOVE MK-I TO #{piece(dest, "L")}",
            "SUBTRACT #{so} FROM #{piece(dest, "L")}"
          ]

        :aft ->
          [
            "IF MK-I >= MK-E",
            "MOVE ZERO TO #{piece(dest, "L")}",
            "ELSE",
            "ADD 1 TO MK-I",
            "SET #{piece(dest, "P")} TO #{sp}",
            "MOVE MK-I TO #{piece(dest, "O")}",
            "MOVE MK-E TO #{piece(dest, "L")}",
            "SUBTRACT MK-I FROM #{piece(dest, "L")}",
            "END-IF"
          ]
      end

    lines =
      [
        "IF #{sl} = 0",
        "MOVE ZERO TO #{piece(dest, "L")}",
        "ELSE"
      ] ++ scan ++ finish ++ ["END-IF"]

    emit(%{st | need_views: true}, lines)
  end

  defp view_scan_lines(sp, so, sl, cmp_rhs) do
    [
      "SET ADDRESS OF MK-VA TO #{sp}",
      "MOVE #{so} TO MK-I",
      "MOVE #{so} TO MK-E",
      "ADD #{sl} TO MK-E",
      "IF #{sl} >= 4",
      "MOVE MK-E TO MK-J",
      "SUBTRACT 3 FROM MK-J",
      "PERFORM FOREVER",
      "IF MK-I >= MK-J",
      "PERFORM UNTIL MK-I >= MK-E OR MK-VA(MK-I:1) = #{cmp_rhs}",
      "ADD 1 TO MK-I",
      "END-PERFORM",
      "EXIT PERFORM",
      "END-IF",
      "IF MK-VA(MK-I:1) = #{cmp_rhs}",
      "EXIT PERFORM",
      "END-IF",
      "IF MK-VA(MK-I + 1:1) = #{cmp_rhs}",
      "ADD 1 TO MK-I",
      "EXIT PERFORM",
      "END-IF",
      "IF MK-VA(MK-I + 2:1) = #{cmp_rhs}",
      "ADD 2 TO MK-I",
      "EXIT PERFORM",
      "END-IF",
      "IF MK-VA(MK-I + 3:1) = #{cmp_rhs}",
      "ADD 3 TO MK-I",
      "EXIT PERFORM",
      "END-IF",
      "ADD 4 TO MK-I",
      "END-PERFORM",
      "ELSE",
      "PERFORM UNTIL MK-I >= MK-E OR MK-VA(MK-I:1) = #{cmp_rhs}",
      "ADD 1 TO MK-I",
      "END-PERFORM",
      "END-IF"
    ]
  end

  defp emit_uncons(ss, dest, %{views?: true} = st) do
    sl = piece(ss, "L")
    so = piece(ss, "O")
    sp = piece(ss, "P")
    g = piece(dest, "G")
    byte = piece(piece(dest, "P"), "A")
    rest = piece(piece(dest, "P"), "R")
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "IF #{sl} = 0",
      "MOVE ZERO TO #{g}",
      "ELSE",
      "MOVE #{k1} TO #{g}",
      "SET ADDRESS OF MK-VA TO #{sp}",
      "MOVE MK-VA(#{so}:1) TO MK-X",
      "MOVE MK-N TO #{byte}",
      "SET #{piece(rest, "P")} TO #{sp}",
      "MOVE #{so} TO #{piece(rest, "O")}",
      "ADD 1 TO #{piece(rest, "O")}",
      "MOVE #{sl} TO #{piece(rest, "L")}",
      "SUBTRACT 1 FROM #{piece(rest, "L")}",
      "END-IF"
    ]

    emit(%{st | need_views: true}, lines)
  end

  defp emit_uncons(ss, dest, st) do
    sl = piece(ss, "L")
    sb = piece(ss, "B")
    g = piece(dest, "G")
    byte = piece(piece(dest, "P"), "A")
    rl = piece(piece(dest, "P"), "R") |> piece("L")
    rb = piece(piece(dest, "P"), "R") |> piece("B")
    {k1, st} = intern_const(st, :u8, 1)

    lines = [
      "IF #{sl} = 0",
      "MOVE ZERO TO #{g}",
      "ELSE",
      "MOVE #{k1} TO #{g}",
      "MOVE #{sb}(1:1) TO MK-X",
      "MOVE MK-N TO #{byte}",
      "MOVE #{sl} TO #{rl}",
      "SUBTRACT 1 FROM #{rl}",
      "IF #{rl} > 0",
      "MOVE #{sb}(2:#{rl}) TO #{rb}(1:#{rl})",
      "END-IF",
      "END-IF"
    ]

    emit(st, lines)
  end

  # -- pictures ------------------------------------------------------------

  # External ABI items (unchanged: L + PIC X(4096) for slice/string).
  defp items_ext(name, lay, level, schema) do
    lvl = pad_level(level)
    sub = level + 2

    case lay do
      :slice ->
        [
          "#{lvl} #{name}.",
          "#{pad_level(sub)} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "B")} PIC X(#{@cap})."
        ]

      :string ->
        [
          "#{lvl} #{name}.",
          "#{pad_level(sub)} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "C")} USAGE BINARY-LONG UNSIGNED.",
          "#{pad_level(sub)} #{piece(name, "B")} PIC X(#{@cap})."
        ]

      {:pair, a, b} ->
        ["#{lvl} #{name}."] ++
          items_ext(piece(name, "A"), a, sub, schema) ++
          items_ext(piece(name, "R"), b, sub, schema)

      {:opt, p} ->
        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED."] ++
          items_ext(piece(name, "P"), p, sub, schema)

      :bunc ->
        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED."] ++
          items_ext(piece(name, "P"), {:pair, :u8, :slice}, sub, schema)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        fields =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            c.fields
            |> Enum.with_index()
            |> Enum.flat_map(fn {fl, fi} ->
              items_ext(piece(name, "C#{ci}F#{fi}"), fl, sub, schema)
            end)
          end)

        ["#{lvl} #{name}.", "#{pad_level(sub)} #{piece(name, "G")} USAGE BINARY-SHORT UNSIGNED."] ++
          fields

      other ->
        ["#{lvl} #{name} USAGE #{usage(other)}."]
    end
  end

  # Internal view items with explicit 8-byte natural alignment for all compound
  # records so every U64/U32/POINTER field sits on a naturally aligned offset
  # (eliminating cob_get_int / cob_get_llint) while keeping identical layout at
  # every nesting level (01, 03, 05, ...).
  defp items_int(name, lay, level, schema) do
    items_int_aligned(name, lay, level, schema, false)
  end

  defp items_int_based(name, lay, schema) do
    items_int_aligned(name, lay, 1, schema, true)
  end

  defp items_int_aligned(name, lay, level, schema, based?) do
    lvl = pad_level(level)
    sub = level + 2
    sub_lvl = pad_level(sub)
    hdr = if based?, do: "#{lvl} #{name} BASED.", else: "#{lvl} #{name}."

    case lay do
      :slice ->
        [
          hdr,
          "#{sub_lvl} #{piece(name, "P")} USAGE POINTER.",
          "#{sub_lvl} #{piece(name, "PR")} REDEFINES #{piece(name, "P")} PIC X(8).",
          "#{sub_lvl} #{piece(name, "O")} USAGE BINARY-LONG UNSIGNED.",
          "#{sub_lvl} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED."
        ]

      :string ->
        [
          hdr,
          "#{sub_lvl} #{piece(name, "P")} USAGE POINTER.",
          "#{sub_lvl} #{piece(name, "PR")} REDEFINES #{piece(name, "P")} PIC X(8).",
          "#{sub_lvl} #{piece(name, "O")} USAGE BINARY-LONG UNSIGNED.",
          "#{sub_lvl} #{piece(name, "L")} USAGE BINARY-LONG UNSIGNED.",
          "#{sub_lvl} #{piece(name, "C")} USAGE BINARY-LONG UNSIGNED.",
          "#{sub_lvl} FILLER PIC X(4)."
        ]

      {:pair, a, b} ->
        {ls, off} =
          emit_aligned_fields([{piece(name, "A"), a}, {piece(name, "R"), b}], sub, 0, schema)

        [hdr] ++ ls ++ pad_filler(sub_lvl, off, 8)

      {:opt, p} ->
        {ls, off} = emit_aligned_fields([{piece(name, "P"), p}], sub, 8, schema)

        [
          hdr,
          "#{sub_lvl} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED.",
          "#{sub_lvl} FILLER PIC X(7)."
        ] ++
          ls ++ pad_filler(sub_lvl, off, 8)

      :bunc ->
        {ls, off} =
          emit_aligned_fields([{piece(name, "P"), {:pair, :u8, :slice}}], sub, 8, schema)

        [
          hdr,
          "#{sub_lvl} #{piece(name, "G")} USAGE BINARY-CHAR UNSIGNED.",
          "#{sub_lvl} FILLER PIC X(7)."
        ] ++
          ls ++ pad_filler(sub_lvl, off, 8)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        field_specs =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            c.fields
            |> Enum.with_index()
            |> Enum.map(fn {fl, fi} -> {piece(name, "C#{ci}F#{fi}"), fl} end)
          end)

        {ls, off} = emit_aligned_fields(field_specs, sub, 8, schema)

        [
          hdr,
          "#{sub_lvl} #{piece(name, "G")} USAGE BINARY-SHORT UNSIGNED.",
          "#{sub_lvl} FILLER PIC X(6)."
        ] ++
          ls ++ pad_filler(sub_lvl, off, 8)

      other ->
        if based? do
          ["#{lvl} #{name} USAGE #{usage(other)} BASED."]
        else
          ["#{lvl} #{name} USAGE #{usage(other)}."]
        end
    end
  end

  defp emit_aligned_fields(field_specs, level, start_off, schema) do
    lvl = pad_level(level)

    {rev_lines, off} =
      Enum.reduce(field_specs, {[], start_off}, fn {fname, flay}, {acc, off} ->
        al = int_lay_align(flay)
        pad = align_pad(off, al)
        acc = if pad > 0, do: ["#{lvl} FILLER PIC X(#{pad})." | acc], else: acc
        off = off + pad
        flines = items_int_aligned(fname, flay, level, schema, false)
        {Enum.reverse(flines) ++ acc, off + int_lay_size(flay, schema)}
      end)

    {Enum.reverse(rev_lines), off}
  end

  defp pad_filler(lvl, off, align) do
    case align_pad(off, align) do
      0 -> []
      pad -> ["#{lvl} FILLER PIC X(#{pad})."]
    end
  end

  defp align_pad(off, align) do
    rem_v = rem(off, align)
    if rem_v == 0, do: 0, else: align - rem_v
  end

  defp round_up(off, align), do: off + align_pad(off, align)

  defp pad_level(1), do: "01"
  defp pad_level(n) when n < 10, do: "0#{n}"
  defp pad_level(n), do: Integer.to_string(n)

  defp usage(:wbool), do: "BINARY-CHAR UNSIGNED"
  defp usage(:u8), do: "BINARY-CHAR UNSIGNED"
  defp usage(:unit), do: "BINARY-CHAR UNSIGNED"
  defp usage(:u32), do: "BINARY-LONG UNSIGNED"
  defp usage(:nat), do: "BINARY-DOUBLE UNSIGNED"
  defp usage(:u64), do: "BINARY-DOUBLE UNSIGNED"
  defp usage(:i64), do: "BINARY-DOUBLE SIGNED"
  defp usage(other), do: boom("cobol: unsupported layout #{inspect(other)}")

  defp index_places(name, lay, schema, places) do
    places = Map.put(places, name, lay)

    case lay do
      {:pair, a, b} ->
        places
        |> then(&index_places(piece(name, "A"), a, schema, &1))
        |> then(&index_places(piece(name, "R"), b, schema, &1))

      {:opt, p} ->
        index_places(piece(name, "P"), p, schema, places)

      :bunc ->
        index_places(piece(name, "P"), {:pair, :u8, :slice}, schema, places)

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        Enum.reduce(Enum.with_index(spec.ctors), places, fn {c, ci}, acc ->
          Enum.reduce(Enum.with_index(c.fields), acc, fn {fl, fi}, acc ->
            index_places(piece(name, "C#{ci}F#{fi}"), fl, schema, acc)
          end)
        end)

      _ ->
        places
    end
  end

  defp int_lay_align(l) when l in [:wbool, :u8, :unit], do: 1
  defp int_lay_align(:u32), do: 4
  defp int_lay_align(_), do: 8

  defp int_lay_size(:wbool, _schema), do: 1
  defp int_lay_size(:u8, _schema), do: 1
  defp int_lay_size(:unit, _schema), do: 1
  defp int_lay_size(:u32, _schema), do: 4
  defp int_lay_size(:nat, _schema), do: 8
  defp int_lay_size(:u64, _schema), do: 8
  defp int_lay_size(:i64, _schema), do: 8
  defp int_lay_size(:slice, _schema), do: 16
  defp int_lay_size(:string, _schema), do: 24
  defp int_lay_size(:bunc, _schema), do: 32

  defp int_lay_size({:pair, a, b}, schema) do
    off = int_lay_size(a, schema)
    off = round_up(off, int_lay_align(b)) + int_lay_size(b, schema)
    round_up(off, 8)
  end

  defp int_lay_size({:opt, p}, schema) do
    round_up(8 + int_lay_size(p, schema), 8)
  end

  defp int_lay_size({:data, dname}, schema) do
    spec = Map.fetch!(schema, dname)

    off =
      spec.ctors
      |> Enum.flat_map(& &1.fields)
      |> Enum.reduce(8, fn fl, acc ->
        round_up(acc, int_lay_align(fl)) + int_lay_size(fl, schema)
      end)

    round_up(off, 8)
  end

  defp move_lines(src, dst, _lay, _st) when src == dst, do: []

  defp move_lines(src, dst, lay, %{views?: true, schema: schema}) do
    if int_lay_size(lay, schema) <= @group_move_limit do
      ["MOVE #{src} TO #{dst}"]
    else
      move_lines_deep(src, dst, lay, schema, true)
    end
  end

  defp move_lines(src, dst, lay, %{views?: false, schema: schema}) do
    move_lines_deep(src, dst, lay, schema, false)
  end

  defp move_lines_deep(src, dst, lay, schema, views?) do
    case lay do
      :slice when not views? ->
        [
          "MOVE #{piece(src, "L")} TO #{piece(dst, "L")}",
          "IF #{piece(src, "L")} > 0",
          "MOVE #{piece(src, "B")}(1:#{piece(src, "L")}) TO #{piece(dst, "B")}(1:#{piece(src, "L")})",
          "END-IF"
        ]

      :string when not views? ->
        [
          "MOVE #{piece(src, "L")} TO #{piece(dst, "L")}",
          "MOVE #{piece(src, "C")} TO #{piece(dst, "C")}",
          "IF #{piece(src, "L")} > 0",
          "MOVE #{piece(src, "B")}(1:#{piece(src, "L")}) TO #{piece(dst, "B")}(1:#{piece(src, "L")})",
          "END-IF"
        ]

      {:pair, a, b} ->
        move_lines_deep(piece(src, "A"), piece(dst, "A"), a, schema, views?) ++
          move_lines_deep(piece(src, "R"), piece(dst, "R"), b, schema, views?)

      {:opt, p} ->
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "IF #{piece(src, "G")} = 1"] ++
          move_lines_deep(piece(src, "P"), piece(dst, "P"), p, schema, views?) ++
          ["END-IF"]

      :bunc when not views? ->
        ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "IF #{piece(src, "G")} = 1"] ++
          move_lines_deep(piece(src, "P"), piece(dst, "P"), {:pair, :u8, :slice}, schema, false) ++
          ["END-IF"]

      {:data, dname} ->
        spec = Map.fetch!(schema, dname)

        whens =
          spec.ctors
          |> Enum.with_index()
          |> Enum.flat_map(fn {c, ci} ->
            lines =
              c.fields
              |> Enum.with_index()
              |> Enum.flat_map(fn {fl, fi} ->
                move_lines_deep(
                  piece(src, "C#{ci}F#{fi}"),
                  piece(dst, "C#{ci}F#{fi}"),
                  fl,
                  schema,
                  views?
                )
              end)

            if lines == [], do: [], else: ["WHEN #{ci}"] ++ lines
          end)

        cond do
          whens == [] ->
            ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"]

          length(spec.ctors) == 1 ->
            ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}"] ++ tl(whens)

          true ->
            ["MOVE #{piece(src, "G")} TO #{piece(dst, "G")}", "EVALUATE #{piece(src, "G")}"] ++
              whens ++ ["END-EVALUATE"]
        end

      _ ->
        ["MOVE #{src} TO #{dst}"]
    end
  end

  defp alloc(lay, st) do
    n = st.tmp + 1
    name = "#{st.tmp_prefix}T#{n}"
    if byte_size(name) > 30, do: boom("cobol: name too long")
    places = index_places(name, lay, st.schema, st.places)
    st = %{st | tmp: n, locals: [{name, lay} | st.locals], places: places}
    {name, st}
  end

  defp alloc_ext(lay, st) do
    n = st.tmp + 1
    name = "#{st.tmp_prefix}X#{n}"
    if byte_size(name) > 30, do: boom("cobol: name too long")
    places = index_places(name, lay, st.schema, st.places)
    st = %{st | tmp: n, ext_locals: [{name, lay} | st.ext_locals], places: places}
    {name, st}
  end

  defp piece(parent, suf) do
    name = parent <> "-" <> suf
    if byte_size(name) > 30, do: boom("cobol: name too long")
    name
  end

  defp emit(st, lines), do: %{st | lines: Enum.reverse(lines) ++ st.lines}

  defp lay_of({:var, name}, st), do: Map.fetch!(st.lays, name)
  defp lay_of({:call, name, _}, st), do: Map.fetch!(st.known, name).ret
  defp lay_of({:let, _n, :erased, _g, _v, body}, st), do: lay_of(body, st)
  defp lay_of({:let, n, lay, _g, _v, body}, st), do: lay_of(body, put_lay(st, n, lay))

  defp lay_of({:letp, a, b, scrut, body}, st) do
    {la, lb} = pair_halves(lay_of(scrut, st))
    lay_of(body, st |> put_lay(a, la) |> put_lay(b, lb))
  end

  defp lay_of(:abort, _st), do: :abort
  defp lay_of({:match, _scrut, []}, _st), do: :abort

  defp lay_of({:match, {:wrd, _k, :none, []}, arms}, st) do
    lay_of(arm_body(arm!(arms, "wnone")), st)
  end

  defp lay_of({:match, scrut, arms}, st) do
    arms
    |> Enum.map(fn {:arm, ctor, binders, body} ->
      binds = binder_lays(scrut, ctor, binders, st)
      st2 = Enum.reduce(binds, st, fn {n, lay}, s -> put_lay(s, n, lay) end)
      lay_of(body, st2)
    end)
    |> Enum.reduce(&merge_lay/2)
  end

  defp lay_of({:pair, a, b}, st), do: {:pair, lay_of(a, st), lay_of(b, st)}
  defp lay_of({:con, data, _, _}, _st), do: {:data, data}
  defp lay_of(:ze, _st), do: :nat
  defp lay_of({:nat, _}, _st), do: :nat
  defp lay_of({:su, _}, _st), do: :nat
  defp lay_of(:tt, _st), do: :unit
  defp lay_of({:byt, _}, _st), do: :slice
  defp lay_of({:str, _}, _st), do: :string
  defp lay_of({:bcat, _, _}, _st), do: :slice
  defp lay_of({:scat, _, _}, _st), do: :string
  defp lay_of({:blen, _}, _st), do: :u64
  defp lay_of({:slen, _}, _st), do: :nat
  defp lay_of({:beq, _, _}, _st), do: :wbool
  defp lay_of({:seq, _, _}, _st), do: :wbool
  defp lay_of({:eqci, _, _, _}, _st), do: :wbool
  defp lay_of({:bsub, _, _, _}, _st), do: :slice
  defp lay_of({:bget, _, _}, _st), do: {:opt, :u8}
  defp lay_of({:btil, _, _}, _st), do: :slice
  defp lay_of({:baft, _, _}, _st), do: :slice
  defp lay_of({:bunc, _}, _st), do: :bunc
  defp lay_of({:sbytes, _}, _st), do: :slice

  defp lay_of({:wrd, k, op, args}, st) do
    cond do
      op in [:eq, :lt, :le] -> :wbool
      op in [:cadd, :csub, :cmul, :div, :rem] -> {:opt, word_lay(k)}
      op == :ton -> :nat
      op == :some -> {:opt, lay_of(hd(args), st)}
      op == :none -> {:opt, :opaque}
      op == true or op == false -> :wbool
      true -> word_lay(k)
    end
  end

  defp lay_of(_tm, st), do: boom("cobol: unsupported in #{st.fun}")

  defp merge_lay(:abort, b), do: b
  defp merge_lay(a, :abort), do: a
  defp merge_lay(:opaque, b), do: b
  defp merge_lay(a, :opaque), do: a
  defp merge_lay({:opt, :opaque}, {:opt, b}), do: {:opt, b}
  defp merge_lay({:opt, a}, {:opt, :opaque}), do: {:opt, a}
  defp merge_lay({:opt, a}, {:opt, b}), do: {:opt, merge_lay(a, b)}

  defp merge_lay({:pair, a1, b1}, {:pair, a2, b2}),
    do: {:pair, merge_lay(a1, a2), merge_lay(b1, b2)}

  defp merge_lay(a, _b), do: a

  defp put_lay(st, name, lay), do: %{st | lays: Map.put(st.lays, name, lay)}

  defp binder_lays(scrut, ctor, binders, st) do
    lays =
      case {lay_of(scrut, st), ctor} do
        {:nat, "suc"} -> [:nat]
        {:nat, "zero"} -> []
        {:wbool, _} -> []
        {{:opt, p}, "wsome"} -> [p]
        {{:opt, _}, "wnone"} -> []
        {:bunc, "just"} -> [{:pair, :u8, :slice}]
        {:bunc, "nothing"} -> []
        {{:data, name}, ctor} -> elem(ctor(st.schema, name, ctor), 1).fields
        _ -> boom("cobol: unsupported in #{st.fun}")
      end

    if length(lays) != length(binders), do: boom("cobol: unsupported in #{st.fun}")
    Enum.zip(binders, lays)
  end

  # -- names ---------------------------------------------------------------

  defp assign(names, used) do
    {rev, _} =
      Enum.reduce(names, {[], used}, fn name, {acc, used} ->
        id = claim(sanitize(name), used)
        {[id | acc], MapSet.put(used, id)}
      end)

    Enum.reverse(rev)
  end

  defp sanitize(name) do
    name
    |> String.upcase()
    |> String.replace(~r/[^A-Z0-9]/, "-")
    |> String.replace(~r/-+/, "-")
    |> String.trim("-")
    |> force_letter()
  end

  defp force_letter(""), do: "M"
  defp force_letter(<<c, _::binary>> = s) when c in ?0..?9, do: force_letter("M-" <> s)
  defp force_letter(s), do: s

  defp claim(base, used) do
    Enum.find_value(Stream.iterate(0, &(&1 + 1)), fn n ->
      cand = candidate(base, n)
      if usable?(cand, used), do: cand
    end)
  end

  defp candidate(base, 0), do: clip(base, 30)

  defp candidate(base, n) do
    reserved = reserved?(clip(base, 30))

    suf =
      cond do
        reserved and n == 1 -> "-K"
        reserved and n < 40 -> "-K#{n}"
        reserved -> "-#{n}"
        true -> "-#{n + 1}"
      end

    root = clip(base, 30 - byte_size(suf))
    clip(root <> suf, 30)
  end

  defp clip(_s, n) when n < 1, do: "M"

  defp clip(s, n) do
    s = s |> String.slice(0, n) |> String.trim_trailing("-")
    s = if s == "", do: "M", else: s
    if String.match?(s, ~r/^[0-9]/), do: clip("M-" <> s, n), else: s
  end

  defp usable?(cand, used) do
    byte_size(cand) <= 30 and String.match?(cand, ~r/^[A-Z][A-Z0-9-]*$/) and
      not String.ends_with?(cand, "-") and not reserved?(cand) and not MapSet.member?(used, cand)
  end

  defp reserved?(word), do: MapSet.member?(CobolWords.words(), word)

  defp boom(msg), do: throw({:cobol, msg})

  defp bitop_program do
    """
    IDENTIFICATION DIVISION.
    PROGRAM-ID. MURO-BITOP.
    DATA DIVISION.
    WORKING-STORAGE SECTION.
    01 IX USAGE BINARY-CHAR UNSIGNED.
    01 POW USAGE BINARY-DOUBLE UNSIGNED.
    01 BA USAGE BINARY-CHAR UNSIGNED.
    01 BB USAGE BINARY-CHAR UNSIGNED.
    01 BITV USAGE BINARY-CHAR UNSIGNED.
    01 CA USAGE BINARY-DOUBLE UNSIGNED.
    01 CB USAGE BINARY-DOUBLE UNSIGNED.
    01 K1-C USAGE BINARY-CHAR UNSIGNED VALUE 1.
    01 K1-U USAGE BINARY-DOUBLE UNSIGNED VALUE 1.
    LINKAGE SECTION.
    01 L-OP USAGE BINARY-CHAR UNSIGNED.
    01 L-WD USAGE BINARY-CHAR UNSIGNED.
    01 L-A USAGE BINARY-DOUBLE UNSIGNED.
    01 L-B USAGE BINARY-DOUBLE UNSIGNED.
    01 L-R USAGE BINARY-DOUBLE UNSIGNED.
    PROCEDURE DIVISION USING BY REFERENCE L-OP L-WD L-A L-B L-R.
    MURO-ENTRY.
        MOVE ZERO TO L-R
        MOVE K1-U TO POW
        MOVE L-A TO CA
        MOVE L-B TO CB
        PERFORM VARYING IX FROM 1 BY 1 UNTIL IX > L-WD
            DIVIDE CA BY 2 GIVING CA REMAINDER BA
            DIVIDE CB BY 2 GIVING CB REMAINDER BB
            IF L-OP = 1
                IF BA = 1 AND BB = 1
                    MOVE K1-C TO BITV
                ELSE
                    MOVE ZERO TO BITV
                END-IF
            END-IF
            IF L-OP = 2
                IF BA = 1 OR BB = 1
                    MOVE K1-C TO BITV
                ELSE
                    MOVE ZERO TO BITV
                END-IF
            END-IF
            IF L-OP = 3
                IF BA = BB
                    MOVE ZERO TO BITV
                ELSE
                    MOVE K1-C TO BITV
                END-IF
            END-IF
            IF BITV = 1
                ADD POW TO L-R
            END-IF
            IF IX < L-WD
                ADD POW TO POW
            END-IF
        END-PERFORM
        GOBACK.
    END PROGRAM MURO-BITOP.
    """
  end
end
