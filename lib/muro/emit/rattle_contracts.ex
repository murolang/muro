defmodule Muro.Emit.Rattle.Contracts do
  @moduledoc false

  # Extract proved, axiom-free, hole-free Muro `evidence` definitions
  # into Rattle `#[total]` + AnTT `requires { ... }` and `ensures { ... }`
  # function contracts.
  #
  # Several proofs of one run with the same hypothesis list, in the same
  # order, share one `requires` sequence and keep every `ensures` block.
  # Across distinct hypothesis lists, the unique longest list wins; a tie
  # emits no contract for that run.
  #
  # Contracts are attached only when:
  # 1. Every `requires` clause is satisfied by at least one concrete
  #    parameter assignment (`witness?/2`).
  # 2. The run's elaborated IR body is a straight, panic-free, call-free
  #    value whose every arithmetic operation and cast stays strictly
  #    inside its target width under the parameter intervals refined from
  #    `requires`, so Rattle's mathematical integer model (`ℕ` / `ℤ`) in
  #    AnTT agrees with the emitted wrapping/checked runtime operation.
  #
  # Emitted clauses strictly use names exported by Anthropic Rattle's
  # `RattleGenerated.Prelude`:
  # - Unsigned (`u8`, `u32`, `u64`, `Nat`, `usize` -> `ℕ`): `+`, `-`, `*`,
  #   propositions `≡`, `≢`, `<`, `≤`, `>`, `≥`, and `Bool` comparators
  #   `eqb`, `ltb`, `leb`.
  # - Signed (`i64` -> `ℤ`): `pos`, `+ℤ`, `-ℤ`, `*ℤ`, and propositions
  #   `≡`, `≢`, `<ℤ`, `≤ℤ`, `>ℤ`, `≥ℤ` (negative literals as `pos 0 -ℤ pos n`).
  # - Propositions vs `Bool`: `requires` emits `Type 0` propositions
  #   (`×`, `⊎`, `≡ true`, `≡ false`); `WBool` `ensures` emits `Bool`
  #   expressions (`true`, `false`, `not`, `&&`, `||`, `ltb`, `leb`, `eqb`).

  @value_lays [:u8, :u32, :u64, :i64, :nat]
  @param_lays [:u8, :u32, :u64, :i64, :wbool, :nat, :slice]
  @word_lays [:u8, :u32, :u64, :i64]
  @unsigned [:u8, :u32, :u64]
  @blocked ~w(requires ensures result specs types contracts self Self deriving tt io the)
  @antt_reserved ~w(
    data record module package open elim axiom abbrev unfold unfolding
    unfoldable ruleset mutual infix infixl infixr Type coe fcoe tcoe com hcom
  ) |> MapSet.new()
  @i64_sign 9_223_372_036_854_775_808
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @u64_max 18_446_744_073_709_551_615
  @sat_budget 4_096
  @sat_per_var 32

  @prec_or 1
  @prec_and 2
  @prec_cmp 3
  @prec_sum 4
  @prec_product 5
  @prec_app 6
  @prec_atom 7

  @op_prec %{
    "⊎" => @prec_or,
    "||" => @prec_or,
    "×" => @prec_and,
    "&&" => @prec_and,
    "≡" => @prec_cmp,
    "≢" => @prec_cmp,
    "<" => @prec_cmp,
    "≤" => @prec_cmp,
    ">" => @prec_cmp,
    "≥" => @prec_cmp,
    "<ℤ" => @prec_cmp,
    "≤ℤ" => @prec_cmp,
    ">ℤ" => @prec_cmp,
    "≥ℤ" => @prec_cmp,
    "+" => @prec_sum,
    "-" => @prec_sum,
    "+ℤ" => @prec_sum,
    "-ℤ" => @prec_sum,
    "*" => @prec_product,
    "*ℤ" => @prec_product
  }

  @doc false
  def collect(book) when is_list(book) do
    reached = axiom_reached(book)
    runs = runs_of(book)
    nat_book = Muro.Prelude.for_check(book)

    book
    |> Enum.flat_map(&candidate(&1, runs, reached, nat_book))
    |> Enum.group_by(& &1.run)
    |> Enum.reduce(%{}, fn {name, cands}, acc ->
      case choose(cands) do
        nil -> acc
        spec -> Map.put(acc, name, spec)
      end
    end)
  end

  @doc """
  Render AnTT `requires { ... }` and `ensures { ... }` blocks for `fun`
  when `spec` is well-typed, satisfiable, and provably overflow-free on
  `ir_body` (or `{:nat_prim, op}`). Returns `[]` when the contract must
  be omitted.
  """
  def blocks(
        %{params: spec_params, hyps: hyps, conclusions: conclusions},
        params,
        ret,
        ir_body,
        book
      )
      when is_list(spec_params) and is_list(params) and is_list(book) do
    rnames = Enum.map(params, fn {_src, rn, _lay} -> rn end)
    lays = Enum.map(params, fn {_src, _rn, lay} -> lay end)

    cond do
      Enum.any?(rnames, &(&1 in @blocked)) ->
        []

      ret not in @value_lays and ret != :wbool ->
        []

      Enum.any?(lays, &(&1 not in @param_lays)) ->
        []

      not distinct_params?(spec_params) or not distinct_ir_params?(params) ->
        []

      true ->
        nat_book = Muro.Prelude.for_check(book)

        with {:ok, env} <- positional_env(spec_params, params),
             {:ok, reqs} <- build_reqs(hyps, env, nat_book),
             {:ok, enss} <- build_enss(conclusions, env, ret, nat_book),
             false <- shadows_prelude?(rnames, reqs ++ enss),
             true <- provable?(reqs, enss, params, ret, ir_body, nat_book) do
          Enum.map(reqs, &format_block("requires", &1.text)) ++
            (enss |> Enum.map(& &1.text) |> Enum.uniq() |> Enum.map(&format_block("ensures", &1)))
        else
          _ -> []
        end
    end
  end

  def blocks(_, _, _, _, _), do: []

  defp positional_env(spec_params, params) when length(spec_params) == length(params) do
    pairs = Enum.zip(spec_params, params)

    if Enum.all?(pairs, fn {{_spec_name, spec_lay}, {_ir_src, _rn, lay}} -> spec_lay == lay end) do
      {:ok,
       Map.new(pairs, fn {{spec_name, _spec_lay}, {ir_src, rn, lay}} ->
         {spec_name, {rn, ir_src, lay}}
       end)}
    else
      :error
    end
  end

  defp positional_env(_, _), do: :error

  defp distinct_params?(params) do
    names = Enum.map(params, &elem(&1, 0))
    length(Enum.uniq(names)) == length(names)
  end

  defp distinct_ir_params?(params) do
    names = Enum.map(params, fn {src, _rn, _lay} -> src end)
    length(Enum.uniq(names)) == length(names)
  end

  defp shadows_prelude?(rnames, entries) do
    used =
      Enum.reduce(entries, MapSet.new(), fn entry, acc ->
        MapSet.union(acc, Map.get(entry, :prelude, MapSet.new()))
      end)

    Enum.any?(rnames, &MapSet.member?(used, &1))
  end

  defp format_block(kind, expr) do
    "#{kind} {\n    #{expr}\n}"
  end

  defp build_reqs(hyps, env, book) do
    Enum.reduce_while(hyps, {:ok, []}, fn hyp, {:ok, acc} ->
      case req_entry(hyp, env, book) do
        {:ok, entry} -> {:cont, {:ok, acc ++ [entry]}}
        :error -> {:halt, :error}
      end
    end)
  end

  defp req_entry({:yes, term}, env, book) do
    case translate_prop(term, :pos, env, book) do
      {:ok, node} -> {:ok, %{text: node.text, ast: node.ast, prelude: node.prelude}}
      :error -> :error
    end
  end

  defp req_entry({:no, term}, env, book) do
    case translate_prop(term, :neg, env, book) do
      {:ok, node} -> {:ok, %{text: node.text, ast: node.ast, prelude: node.prelude}}
      :error -> :error
    end
  end

  defp req_entry(_, _, _), do: :error

  defp build_enss(conclusions, env, ret, book) do
    Enum.reduce_while(conclusions, {:ok, []}, fn concl, {:ok, acc} ->
      case ens_entry(concl, env, ret, book) do
        {:ok, entry} -> {:cont, {:ok, acc ++ [entry]}}
        :error -> {:halt, :error}
      end
    end)
  end

  defp ens_entry({:bool, true}, _env, :wbool, _book),
    do: {:ok, %{text: "result ≡ true", ast: {:bool, true}, prelude: MapSet.new(["true"])}}

  defp ens_entry({:bool, false}, _env, :wbool, _book),
    do: {:ok, %{text: "result ≡ false", ast: {:bool, false}, prelude: MapSet.new(["false"])}}

  defp ens_entry({:eq, term}, env, ret, book) when ret in [:wbool | @value_lays] do
    case translate_val(term, env, book) do
      {:ok, node, ^ret} ->
        rhs = if node.prec <= @prec_cmp, do: "(" <> node.text <> ")", else: node.text
        {:ok, %{text: "result ≡ " <> rhs, ast: node.ast, prelude: node.prelude}}

      _ ->
        :error
    end
  end

  defp ens_entry(_, _, _, _), do: :error

  defp choose(cands) do
    groups = Enum.group_by(cands, & &1.hyps)
    ranked = Enum.map(groups, fn {hyps, items} -> {length(hyps), items} end)
    max = ranked |> Enum.map(&elem(&1, 0)) |> Enum.max()
    winners = Enum.filter(ranked, fn {n, _} -> n == max end)

    case winners do
      [{_, items}] ->
        %{
          params: hd(items).params,
          hyps: hd(items).hyps,
          conclusions: items |> Enum.flat_map(& &1.conclusions) |> Enum.uniq()
        }

      _ ->
        nil
    end
  end

  defp candidate(d, runs, reached, book) do
    with true <- evidence?(d),
         true <- not hole?(Map.get(d, :type)) and not hole?(Map.get(d, :body)),
         true <- empty?(Map.get(reached, d.name)),
         {:ok, params, hyps, ty, lhs, rhs} <- peel(Map.get(d, :type)),
         true <- distinct_params?(params),
         {:ok, lay} <- lay_of(ty),
         {:ok, fname} <- fname_of(lhs),
         true <- lhs_ok?(lhs, fname, params),
         true <- once?(d.type, fname),
         %{params: ^params, ret: ^lay} <- Map.get(runs, fname),
         true <- hyps_ok?(hyps, params, book),
         {:ok, concl} <- conclusion(lay, rhs, params, book) do
      [%{run: fname, params: params, hyps: hyps, conclusions: [concl]}]
    else
      _ -> []
    end
  end

  defp evidence?(d) do
    is_map(d) and is_binary(Map.get(d, :name)) and Map.get(d, :mode) == :evidence and
      Map.get(d, :kind) != :axiom and Map.get(d, :body) != nil
  end

  defp empty?(nil), do: true
  defp empty?(set), do: MapSet.size(set) == 0

  defp runs_of(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      if run?(d) do
        case run_shape(d) do
          nil -> acc
          shape -> Map.put(acc, d.name, shape)
        end
      else
        acc
      end
    end)
  end

  defp run?(d) do
    is_map(d) and is_binary(Map.get(d, :name)) and Map.get(d, :name) != "main" and
      Map.get(d, :mode) == :run and Map.get(d, :kind) != :axiom and
      Map.get(d, :export, true) != false
  end

  defp run_shape(d) do
    case peel_run(Map.get(d, :type)) do
      {:ok, params, ret} -> %{params: params, ret: ret}
      :error -> nil
    end
  end

  defp peel_run(type) do
    with {:ok, params, rest} <- take_params(type, []),
         false <- hyp_pi?(rest),
         {:ok, lay} <- lay_of(rest) do
      {:ok, params, lay}
    else
      _ -> :error
    end
  end

  defp peel(type) do
    with {:ok, params, rest} <- take_params(type, []),
         {:ok, hyps, ty, lhs, rhs} <- take_hyps(rest, []) do
      {:ok, params, hyps, ty, lhs, rhs}
    end
  end

  defp take_params({:ann, t, _}, acc), do: take_params(t, acc)

  defp take_params({:pi, q, dom, name, cod}, acc) when is_binary(name) do
    cond do
      erased?(q) ->
        :error

      hyp?(dom) ->
        {:ok, acc, {:pi, q, dom, name, cod}}

      true ->
        case lay_of(dom) do
          {:ok, lay} -> take_params(cod, acc ++ [{name, lay}])
          :error -> :error
        end
    end
  end

  defp take_params(type, acc), do: {:ok, acc, type}

  defp take_hyps({:ann, t, _}, acc), do: take_hyps(t, acc)

  defp take_hyps({:pi, q, dom, name, cod}, acc) when is_binary(name) do
    if erased?(q) do
      :error
    else
      case hyp_of(dom) do
        {:ok, hyp} -> take_hyps(cod, acc ++ [hyp])
        :error -> :error
      end
    end
  end

  defp take_hyps({:idt, ty, lhs, rhs}, acc), do: {:ok, acc, ty, lhs, rhs}
  defp take_hyps(_, _), do: :error

  defp hyp_pi?({:ann, t, _}), do: hyp_pi?(t)
  defp hyp_pi?({:pi, _q, dom, _name, _cod}), do: hyp?(dom)
  defp hyp_pi?(_), do: false

  defp hyp?(dom), do: match?({:ok, _}, hyp_of(dom))

  defp hyp_of({:ann, t, _}), do: hyp_of(t)

  defp hyp_of({:idt, ty, lhs, rhs}) do
    case lay_of(ty) do
      {:ok, :wbool} ->
        case strip(rhs) do
          {:word, true, []} -> {:ok, {:yes, lhs}}
          {:word, false, []} -> {:ok, {:no, lhs}}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  defp hyp_of(_), do: :error

  defp conclusion(:wbool, rhs, params, book) do
    case strip(rhs) do
      {:word, true, []} ->
        {:ok, {:bool, true}}

      {:word, false, []} ->
        {:ok, {:bool, false}}

      _ ->
        case translate_val(rhs, env_of(params), book) do
          {:ok, _, :wbool} -> {:ok, {:eq, rhs}}
          _ -> :error
        end
    end
  end

  defp conclusion(lay, rhs, params, book) when lay in @value_lays do
    case translate_val(rhs, env_of(params), book) do
      {:ok, _, ^lay} -> {:ok, {:eq, rhs}}
      _ -> :error
    end
  end

  defp conclusion(_, _, _, _), do: :error

  defp hyps_ok?(hyps, params, book) do
    env = env_of(params)
    Enum.all?(hyps, &match?({:ok, _}, req_entry(&1, env, book)))
  end

  defp env_of(params) do
    Map.new(params, fn {name, lay} -> {name, {name, name, lay}} end)
  end

  defp lhs_ok?(lhs, fname, params) do
    {head, args} = spine(lhs)
    wanted = Enum.map(params, &elem(&1, 0))

    head in [{:var, fname}, {:def, fname}] and length(args) == length(wanted) and
      Enum.all?(Enum.zip(args, wanted), fn {arg, name} ->
        arg in [{:var, name}, {:def, name}]
      end)
  end

  defp fname_of(lhs) do
    case spine(lhs) do
      {{:var, n}, _} when is_binary(n) -> {:ok, n}
      {{:def, n}, _} when is_binary(n) -> {:ok, n}
      _ -> :error
    end
  end

  defp spine(tm), do: spine(strip(tm), [])
  defp spine({:app, f, a}, acc), do: spine(strip(f), [strip(a) | acc])
  defp spine(head, acc), do: {strip(head), acc}

  defp once?(type, fname), do: Enum.count(names(type, []), &(&1 == fname)) == 1

  defp names({:var, n}, acc) when is_binary(n), do: [n | acc]
  defp names({:def, n}, acc) when is_binary(n), do: [n | acc]
  defp names(t, acc) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.reduce(acc, &names/2)
  defp names(t, acc) when is_list(t), do: Enum.reduce(t, acc, &names/2)
  defp names(_, acc), do: acc

  defp lay_of(t) do
    case strip(t) do
      :nat -> {:ok, :nat}
      :slice -> {:ok, :slice}
      :i64 -> {:ok, :i64}
      {:word, {:ty, k}, []} when k in [:u8, :u32, :u64] -> {:ok, k}
      {:word, :bool, []} -> {:ok, :wbool}
      _ -> :error
    end
  end

  defp erased?(q), do: Muro.Grade.kernel_qty(q) == :erased

  defp strip({:ann, t, _}), do: strip(t)
  defp strip(t), do: t

  defp hole?({:hole, _}), do: true
  defp hole?({:hole, _, _}), do: true
  defp hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&hole?/1)
  defp hole?(t) when is_list(t), do: Enum.any?(t, &hole?/1)
  defp hole?(_), do: false

  @doc false
  def axiom_reached(book) do
    axioms =
      for %{kind: :axiom, name: name} <- book, is_binary(name), do: name

    direct = Map.new(term_decls(book), fn d -> {d.name, refs(d)} end)
    closure(direct, MapSet.new(axioms))
  end

  defp term_decls(book) do
    Enum.filter(book, fn d ->
      is_map(d) and is_binary(Map.get(d, :name)) and
        (Map.get(d, :kind) == :axiom or Map.get(d, :mode) in [:run, :evidence, :spec])
    end)
  end

  defp refs(d) do
    mentioned(Map.get(d, :body), mentioned(Map.get(d, :type), [])) |> Enum.uniq()
  end

  defp mentioned({:var, n}, acc) when is_binary(n), do: [n | acc]
  defp mentioned({:def, n}, acc) when is_binary(n), do: [n | acc]

  defp mentioned(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &mentioned/2)
  end

  defp mentioned(t, acc) when is_list(t), do: Enum.reduce(t, acc, &mentioned/2)
  defp mentioned(_, acc), do: acc

  defp closure(direct, axiom_names) do
    init =
      Map.new(direct, fn {n, _} ->
        {n, if(MapSet.member?(axiom_names, n), do: MapSet.new([n]), else: MapSet.new())}
      end)

    fix(direct, init, map_size(direct) + 1)
  end

  defp fix(_direct, acc, 0), do: acc

  defp fix(direct, acc, fuel) do
    next =
      Map.new(acc, fn {n, set} ->
        set =
          Enum.reduce(Map.get(direct, n, []), set, fn r, set ->
            MapSet.union(set, Map.get(acc, r, MapSet.new()))
          end)

        {n, set}
      end)

    if next == acc, do: acc, else: fix(direct, next, fuel - 1)
  end

  # ---------------------------------------------------------------------
  # Term -> AnTT expression translation (`RattleGenerated.Prelude`)
  # ---------------------------------------------------------------------

  # Translate a `WBool` Muro term with polarity (`:pos` for `≡ wtrue`,
  # `:neg` for `≡ wfalse`) into an AnTT proposition (`Type 0`).
  defp translate_prop({:ann, t, _}, pol, env, book), do: translate_prop(t, pol, env, book)

  defp translate_prop({:word, op, [a, b]}, pol, env, book) when op in [:eq, :lt, :le] do
    case same_val(a, b, env, book, @word_lays) do
      {:ok, na, nb, k} ->
        {printed_op, ast_op} = prop_cmp_ops(k, op, pol)
        {:ok, bin_node(na, printed_op, nb, {:cmp, ast_op, na.ast, nb.ast, k})}

      :error ->
        :error
    end
  end

  defp translate_prop({:mwbool, _, _, _, _} = term, pol, env, book) do
    case mwbool_op(term) do
      {:not, a} ->
        translate_prop(a, flip_pol(pol), env, book)

      {:id, a} ->
        translate_prop(a, pol, env, book)

      {:and, a, b} when pol == :pos ->
        with {:ok, pa} <- translate_prop(a, :pos, env, book),
             {:ok, pb} <- translate_prop(b, :pos, env, book) do
          {:ok, bin_node(pa, "×", pb, {:logic, "∧", pa.ast, pb.ast})}
        end

      {:and, a, b} when pol == :neg ->
        with {:ok, pa} <- translate_prop(a, :neg, env, book),
             {:ok, pb} <- translate_prop(b, :neg, env, book) do
          {:ok, bin_node(pa, "⊎", pb, {:logic, "∨", pa.ast, pb.ast})}
        end

      {:or, a, b} when pol == :pos ->
        with {:ok, pa} <- translate_prop(a, :pos, env, book),
             {:ok, pb} <- translate_prop(b, :pos, env, book) do
          {:ok, bin_node(pa, "⊎", pb, {:logic, "∨", pa.ast, pb.ast})}
        end

      {:or, a, b} when pol == :neg ->
        with {:ok, pa} <- translate_prop(a, :neg, env, book),
             {:ok, pb} <- translate_prop(b, :neg, env, book) do
          {:ok, bin_node(pa, "×", pb, {:logic, "∧", pa.ast, pb.ast})}
        end

      :other ->
        :error
    end
  end

  defp translate_prop(term, pol, env, book) do
    case translate_val(term, env, book) do
      {:ok, node, :wbool} ->
        case pol do
          :pos ->
            rhs = atom("true", {:bool, true}, ["true"])
            {:ok, bin_node(node, "≡", rhs, node.ast)}

          :neg ->
            rhs = atom("false", {:bool, false}, ["false"])
            {:ok, bin_node(node, "≡", rhs, {:un, :not, node.ast})}
        end

      _ ->
        :error
    end
  end

  defp flip_pol(:pos), do: :neg
  defp flip_pol(:neg), do: :pos

  defp mwbool_op({:mwbool, e, _x, _p, arms}) when is_list(arms) do
    case wbool_branches(arms) do
      {t, f} ->
        case {strip_ann(t), strip_ann(f)} do
          {{:word, false, []}, {:word, true, []}} -> {:not, e}
          {{:word, true, []}, {:word, false, []}} -> {:id, e}
          {b, {:word, false, []}} -> {:and, e, b}
          {{:word, true, []}, b} -> {:or, e, b}
          _ -> :other
        end

      :other ->
        :other
    end
  end

  defp wbool_branches([{"wtrue", [], t}, {"wfalse", [], f}]), do: {t, f}
  defp wbool_branches([{"wfalse", [], f}, {"wtrue", [], t}]), do: {t, f}
  defp wbool_branches(_), do: :other

  defp strip_ann({:ann, t, _}), do: strip_ann(t)
  defp strip_ann(t), do: t

  defp prop_cmp_ops(:i64, :eq, :pos), do: {"≡", "≡"}
  defp prop_cmp_ops(:i64, :eq, :neg), do: {"≢", "≢"}
  defp prop_cmp_ops(:i64, :lt, :pos), do: {"<ℤ", "<"}
  defp prop_cmp_ops(:i64, :lt, :neg), do: {"≥ℤ", "≥"}
  defp prop_cmp_ops(:i64, :le, :pos), do: {"≤ℤ", "≤"}
  defp prop_cmp_ops(:i64, :le, :neg), do: {">ℤ", ">"}
  defp prop_cmp_ops(_u, :eq, :pos), do: {"≡", "≡"}
  defp prop_cmp_ops(_u, :eq, :neg), do: {"≢", "≢"}
  defp prop_cmp_ops(_u, :lt, :pos), do: {"<", "<"}
  defp prop_cmp_ops(_u, :lt, :neg), do: {"≥", "≥"}
  defp prop_cmp_ops(_u, :le, :pos), do: {"≤", "≤"}
  defp prop_cmp_ops(_u, :le, :neg), do: {">", ">"}

  # Translate a Muro term into an AnTT value expression (`ℕ`, `ℤ`, or `Bool`).
  defp translate_val({:ann, t, _}, env, book), do: translate_val(t, env, book)

  defp translate_val({:var, name}, env, _book) when is_binary(name) do
    case Map.get(env, name) do
      {rn, ir_src, lay} when lay in [:u8, :u32, :u64, :i64, :wbool, :nat] ->
        {:ok, atom(antt_ident(rn), {:id, ir_src, lay}), lay}

      _ ->
        :error
    end
  end

  defp translate_val({:def, name}, env, book) when is_binary(name) do
    translate_val({:var, name}, env, book)
  end

  defp translate_val(:ze, _env, _book), do: {:ok, atom("0", {:num, 0, :nat}), :nat}

  defp translate_val({:nat, n}, _env, _book) when is_integer(n) and n >= 0 and n <= @u64_max do
    {:ok, atom(Integer.to_string(n), {:num, n, :nat}), :nat}
  end

  defp translate_val({:su, t}, env, book) do
    case translate_val(t, env, book) do
      {:ok, node, :nat} ->
        one = atom("1", {:num, 1, :nat})
        {:ok, bin_node(node, "+", one, {:bin, "+", node.ast, one.ast, :nat}), :nat}

      _ ->
        :error
    end
  end

  defp translate_val({:app, _, _} = tm, env, book) do
    case spine(tm) do
      {head, [a, b]} when head in [{:var, "plus"}, {:def, "plus"}] ->
        if Muro.Emit.NatPrim.op_of("plus", book) == {:ok, :plus} do
          with {:ok, na, :nat} <- translate_val(a, env, book),
               {:ok, nb, :nat} <- translate_val(b, env, book) do
            {:ok, bin_node(na, "+", nb, {:bin, "+", na.ast, nb.ast, :nat}), :nat}
          else
            _ -> :error
          end
        else
          :error
        end

      {head, [a, b]} when head in [{:var, "times"}, {:def, "times"}] ->
        if Muro.Emit.NatPrim.op_of("times", book) == {:ok, :times} do
          with {:ok, na, :nat} <- translate_val(a, env, book),
               {:ok, nb, :nat} <- translate_val(b, env, book) do
            {:ok, bin_node(na, "*", nb, {:bin, "*", na.ast, nb.ast, :nat}), :nat}
          else
            _ -> :error
          end
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp translate_val({:word, true, []}, _env, _book),
    do: {:ok, atom("true", {:bool, true}, ["true"]), :wbool}

  defp translate_val({:word, false, []}, _env, _book),
    do: {:ok, atom("false", {:bool, false}, ["false"]), :wbool}

  defp translate_val({:word, {:of, :i64}, args}, _env, _book) do
    case nat_payload(args) do
      {:ok, n} ->
        val = signed(:i64, Muro.Word.residue(:i64, n))
        {:ok, i64_lit_node(val), :i64}

      :error ->
        :error
    end
  end

  defp translate_val({:word, {:of, k}, args}, _env, _book) when k in @unsigned do
    case nat_payload(args) do
      {:ok, n} ->
        val = Muro.Word.residue(k, n)
        {:ok, atom(Integer.to_string(val), {:num, val, k}), k}

      :error ->
        :error
    end
  end

  defp translate_val({:word, op, [a, b]}, env, book) when op in [:add, :sub, :mul] do
    ast_sym = %{add: "+", sub: "-", mul: "*"}

    case same_val(a, b, env, book, @word_lays) do
      {:ok, na, nb, :i64} ->
        printed = %{add: "+ℤ", sub: "-ℤ", mul: "*ℤ"}[op]
        {:ok, bin_node(na, printed, nb, {:bin, ast_sym[op], na.ast, nb.ast, :i64}), :i64}

      {:ok, na, nb, k} ->
        s = ast_sym[op]
        {:ok, bin_node(na, s, nb, {:bin, s, na.ast, nb.ast, k}), k}

      :error ->
        :error
    end
  end

  # In value position (`Bool`), `RattleGenerated.Prelude` exports `eqb`,
  # `ltb`, and `leb` over `ℕ` (unsigned words).
  defp translate_val({:word, op, [a, b]}, env, book) when op in [:eq, :lt, :le] do
    fn_name = %{eq: "eqb", lt: "ltb", le: "leb"}[op]
    ast_op = %{eq: "≡", lt: "<", le: "≤"}[op]

    case same_val(a, b, env, book, @unsigned) do
      {:ok, na, nb, k} ->
        {:ok, app2(fn_name, na, nb, {:cmp, ast_op, na.ast, nb.ast, k}), :wbool}

      :error ->
        :error
    end
  end

  defp translate_val({:mwbool, _, _, _, _} = term, env, book) do
    case mwbool_op(term) do
      {:not, a} ->
        case translate_val(a, env, book) do
          {:ok, node, :wbool} ->
            {:ok, app1("not", node, {:un, :not, node.ast}), :wbool}

          _ ->
            :error
        end

      {:id, a} ->
        case translate_val(a, env, book) do
          {:ok, node, :wbool} -> {:ok, node, :wbool}
          _ -> :error
        end

      {:and, a, b} ->
        case same_val(a, b, env, book, [:wbool]) do
          {:ok, na, nb, :wbool} ->
            {:ok, bin_node(na, "&&", nb, {:logic, "∧", na.ast, nb.ast}), :wbool}

          :error ->
            :error
        end

      {:or, a, b} ->
        case same_val(a, b, env, book, [:wbool]) do
          {:ok, na, nb, :wbool} ->
            {:ok, bin_node(na, "||", nb, {:logic, "∨", na.ast, nb.ast}), :wbool}

          :error ->
            :error
        end

      :other ->
        :error
    end
  end

  defp translate_val({:word, {:cast, k}, [a]}, env, book) when k in @unsigned do
    case translate_val(a, env, book) do
      {:ok, node, src} when src in @unsigned ->
        if rank(src) <= rank(k) do
          {:ok, %{node | ast: {:cast, k, node.ast}}, k}
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp translate_val({:xlen, {:var, name}}, env, _book) when is_binary(name) do
    case Map.get(env, name) do
      {rn, ir_src, :slice} -> {:ok, atom("#{antt_ident(rn)}.n", {:slen, ir_src}), :u64}
      _ -> :error
    end
  end

  defp translate_val({:xlen, {:def, name}}, env, book) when is_binary(name) do
    translate_val({:xlen, {:var, name}}, env, book)
  end

  defp translate_val(_, _, _), do: :error

  defp same_val(a, b, env, book, kinds) do
    with {:ok, na, ka} <- translate_val(a, env, book),
         {:ok, nb, kb} <- translate_val(b, env, book),
         true <- ka == kb and ka in kinds do
      {:ok, na, nb, ka}
    else
      _ -> :error
    end
  end

  defp antt_ident(rn) do
    if MapSet.member?(@antt_reserved, rn), do: "«#{rn}»", else: rn
  end

  defp i64_lit_node(val) when val >= 0 do
    app1("pos", atom(Integer.to_string(val), {:num, val, :i64}), {:num, val, :i64})
  end

  defp i64_lit_node(val) when val < 0 do
    zero = app1("pos", atom("0", {:num, 0, :i64}), {:num, 0, :i64})
    mag = app1("pos", atom(Integer.to_string(-val), {:num, -val, :i64}), {:num, -val, :i64})
    bin_node(zero, "-ℤ", mag, {:num, val, :i64})
  end

  defp atom(text, ast, prelude \\ []) do
    %{text: text, prec: @prec_atom, ast: ast, prelude: MapSet.new(prelude)}
  end

  defp app1(name, arg, ast) do
    atxt = if arg.prec < @prec_atom, do: "(" <> arg.text <> ")", else: arg.text

    %{
      text: name <> " " <> atxt,
      prec: @prec_app,
      ast: ast,
      prelude: MapSet.put(arg.prelude, name)
    }
  end

  defp app2(name, a, b, ast) do
    atxt = if a.prec < @prec_atom, do: "(" <> a.text <> ")", else: a.text
    btxt = if b.prec < @prec_atom, do: "(" <> b.text <> ")", else: b.text

    %{
      text: name <> " " <> atxt <> " " <> btxt,
      prec: @prec_app,
      ast: ast,
      prelude: a.prelude |> MapSet.union(b.prelude) |> MapSet.put(name)
    }
  end

  defp bin_node(left, op, right, ast) do
    prec = Map.fetch!(@op_prec, op)
    ltxt = if wrap?(left, op, prec, :left), do: "(" <> left.text <> ")", else: left.text
    rtxt = if wrap?(right, op, prec, :right), do: "(" <> right.text <> ")", else: right.text

    %{
      text: ltxt <> " " <> op <> " " <> rtxt,
      prec: prec,
      op: op,
      ast: ast,
      prelude: MapSet.union(left.prelude, right.prelude)
    }
  end

  defp wrap?(%{prec: cp} = node, op, prec, side) do
    cop = Map.get(node, :op)

    cond do
      op in ["×", "⊎"] and cp <= @prec_cmp -> true
      cp < prec -> true
      side == :right and cp == prec -> true
      cp == prec and cop not in [nil, op] -> true
      true -> false
    end
  end

  defp nat_payload([one]), do: nat_of(one)
  defp nat_payload(_), do: :error

  defp nat_of(:ze), do: {:ok, 0}
  defp nat_of({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}
  defp nat_of(n) when is_integer(n) and n >= 0, do: {:ok, n}
  defp nat_of({:ann, t, _}), do: nat_of(t)

  defp nat_of({:su, t}) do
    case nat_of(t) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_of(_), do: :error

  defp signed(:i64, n) when n >= @i64_sign, do: n - Muro.Word.modulus(:i64)
  defp signed(_k, n), do: n

  defp rank(:u8), do: 0
  defp rank(:u32), do: 1
  defp rank(:u64), do: 2

  # ---------------------------------------------------------------------
  # Soundness & satisfiability verification
  # ---------------------------------------------------------------------

  defp provable?(reqs, enss, params, ret, ir_body, book) do
    req_asts = Enum.map(reqs, & &1.ast)
    ens_asts = Enum.map(enss, & &1.ast)

    with {:ok, env0} <- base_env(params),
         {:ok, env} <- refine_all(req_asts, env0),
         :ok <- check_clauses(req_asts, env, :bool),
         :ok <- check_clauses(ens_asts, env, ret_kind(ret)),
         true <- witness?(req_asts, env0),
         :ok <- check_ir_body(ir_body, params, ret, env, book) do
      true
    else
      _ -> false
    end
  end

  defp ret_kind(:wbool), do: :bool
  defp ret_kind(:nat), do: {:int, :nat}
  defp ret_kind(k) when k in @word_lays, do: {:int, k}

  defp base_env(params) do
    Enum.reduce_while(params, {:ok, %{}}, fn {src, _rn, lay}, {:ok, env} ->
      case initial(lay) do
        :error -> {:halt, :error}
        val -> {:cont, {:ok, Map.put(env, src, val)}}
      end
    end)
  end

  defp initial(:u8), do: {:int, 0, 255, :u8}
  defp initial(:u32), do: {:int, 0, 4_294_967_295, :u32}
  defp initial(:u64), do: {:int, 0, @u64_max, :u64}
  defp initial(:nat), do: {:int, 0, @u64_max, :nat}
  defp initial(:i64), do: {:int, @i64_min, @i64_max, :i64}
  defp initial(:wbool), do: :bool
  defp initial(:slice), do: :slice
  defp initial(_), do: :error

  defp bounds(:u8), do: {0, 255}
  defp bounds(:u32), do: {0, 4_294_967_295}
  defp bounds(:u64), do: {0, @u64_max}
  defp bounds(:nat), do: {0, @u64_max}
  defp bounds(:i64), do: {@i64_min, @i64_max}
  defp bounds(_), do: {1, 0}

  defp fits?(lo, hi, ty) when lo <= hi do
    {a, b} = bounds(ty)
    a <= lo and hi <= b
  end

  defp fits?(_, _, _), do: false

  defp refine_all(asts, env) do
    Enum.reduce_while(asts, {:ok, env}, fn ast, {:ok, cur} ->
      case refine_one(ast, cur) do
        {:ok, next} -> {:cont, {:ok, next}}
        :none -> {:cont, {:ok, cur}}
        :empty -> {:halt, :error}
      end
    end)
  end

  defp refine_one({:logic, "∧", a, b}, env) do
    with {:ok, env1} <- keep_or_same(refine_one(a, env), env),
         {:ok, env2} <- keep_or_same(refine_one(b, env1), env1) do
      {:ok, env2}
    end
  end

  defp refine_one({:un, :not, {:cmp, op, l, r, k}}, env) do
    case negate_cmp(op) do
      nil -> :none
      nop -> refine_cmp(nop, l, r, k, env)
    end
  end

  defp refine_one({:cmp, op, l, r, k}, env), do: refine_cmp(op, l, r, k, env)
  defp refine_one(_, _env), do: :none

  defp keep_or_same({:ok, env}, _prev), do: {:ok, env}
  defp keep_or_same(:none, prev), do: {:ok, prev}
  defp keep_or_same(:empty, _prev), do: :empty

  defp negate_cmp("<"), do: "≥"
  defp negate_cmp("≤"), do: ">"
  defp negate_cmp(_), do: nil

  defp flip_cmp("<"), do: ">"
  defp flip_cmp("≤"), do: "≥"
  defp flip_cmp(">"), do: "<"
  defp flip_cmp("≥"), do: "≤"
  defp flip_cmp("≡"), do: "≡"
  defp flip_cmp(_), do: nil

  defp refine_cmp(op, {:id, lname, _}, {:id, rname, _} = right, _k, env) do
    env = record_rel(op, lname, rname, env)

    case tighten(op, lname, right, env) do
      {:ok, env2} -> {:ok, env2}
      :empty -> :empty
      :none -> {:ok, env}
    end
  end

  defp refine_cmp(op, {:id, name, _}, right, _k, env), do: tighten(op, name, right, env)

  defp refine_cmp(op, left, {:id, name, _}, _k, env) do
    case flip_cmp(op) do
      nil -> :none
      fop -> tighten(fop, name, left, env)
    end
  end

  defp refine_cmp(_, _, _, _, _), do: :none

  defp record_rel(op, l, r, env) do
    rels = Map.get(env, :__rel__, MapSet.new())

    next =
      case op do
        "≤" -> MapSet.put(rels, {:le, l, r})
        "<" -> rels |> MapSet.put({:lt, l, r}) |> MapSet.put({:le, l, r})
        "≥" -> MapSet.put(rels, {:le, r, l})
        ">" -> rels |> MapSet.put({:lt, r, l}) |> MapSet.put({:le, r, l})
        "≡" -> rels |> MapSet.put({:le, l, r}) |> MapSet.put({:le, r, l})
        _ -> rels
      end

    Map.put(env, :__rel__, next)
  end

  defp has_rel?(env, kind, l, r) do
    env |> Map.get(:__rel__, MapSet.new()) |> MapSet.member?({kind, l, r})
  end

  defp tighten(op, name, rhs, env) do
    case {Map.get(env, name), interval_of(rhs, env)} do
      {{:int, lo, hi, ty}, {:ok, {:int, c, c, _}}} ->
        {nlo, nhi} =
          case op do
            "<" -> {lo, min(hi, c - 1)}
            "≤" -> {lo, min(hi, c)}
            ">" -> {max(lo, c + 1), hi}
            "≥" -> {max(lo, c), hi}
            "≡" -> {max(lo, c), min(hi, c)}
            _ -> {lo, hi}
          end

        if nlo <= nhi, do: {:ok, Map.put(env, name, {:int, nlo, nhi, ty})}, else: :empty

      _ ->
        :none
    end
  end

  defp check_clauses(asts, env, expected) do
    if Enum.all?(asts, fn ast -> clause_ok?(ast, env, expected) end), do: :ok, else: :error
  end

  defp clause_ok?(ast, env, :bool), do: interval_of(ast, env) == {:ok, :bool}

  defp clause_ok?(ast, env, {:int, ty}) do
    case interval_of(ast, env) do
      {:ok, {:int, lo, hi, ^ty}} -> fits?(lo, hi, ty)
      _ -> false
    end
  end

  defp interval_of({:bool, _}, _env), do: {:ok, :bool}

  defp interval_of({:id, name, _}, env) do
    case Map.get(env, name) do
      nil -> :error
      val -> {:ok, val}
    end
  end

  defp interval_of({:num, n, ty}, _env) do
    if fits?(n, n, ty), do: {:ok, {:int, n, n, ty}}, else: :error
  end

  defp interval_of({:slen, name}, env) do
    case Map.get(env, name) do
      :slice -> {:ok, {:int, 0, @u64_max, :u64}}
      _ -> :error
    end
  end

  defp interval_of({:cast, k, inner}, env) do
    case interval_of(inner, env) do
      {:ok, {:int, lo, hi, _src}} ->
        if fits?(lo, hi, k), do: {:ok, {:int, lo, hi, k}}, else: :error

      _ ->
        :error
    end
  end

  defp interval_of({:un, :not, inner}, env) do
    if interval_of(inner, env) == {:ok, :bool}, do: {:ok, :bool}, else: :error
  end

  defp interval_of({:logic, _op, a, b}, env) do
    if interval_of(a, env) == {:ok, :bool} and interval_of(b, env) == {:ok, :bool},
      do: {:ok, :bool},
      else: :error
  end

  defp interval_of({:cmp, _op, a, b, _k}, env) do
    with {:ok, {:int, _, _, ta}} <- interval_of(a, env),
         {:ok, {:int, _, _, tb}} <- interval_of(b, env),
         true <- ta == tb do
      {:ok, :bool}
    else
      _ -> :error
    end
  end

  defp interval_of({:bin, "-", {:id, aname, _} = a, {:id, bname, _} = b, ty}, env) do
    with {:ok, {:int, alo, ahi, ^ty}} <- interval_of(a, env),
         {:ok, {:int, blo, bhi, ^ty}} <- interval_of(b, env) do
      rel_sub_interval(aname, bname, alo, ahi, blo, bhi, ty, env)
    else
      _ -> :error
    end
  end

  defp interval_of({:bin, op, a, b, ty}, env) do
    with {:ok, {:int, alo, ahi, ^ty}} <- interval_of(a, env),
         {:ok, {:int, blo, bhi, ^ty}} <- interval_of(b, env) do
      interval_arith(op, alo, ahi, blo, bhi, ty)
    else
      _ -> :error
    end
  end

  defp interval_of(_, _env), do: :error

  defp rel_sub_interval(aname, bname, alo, ahi, blo, bhi, ty, env) do
    cond do
      aname == bname ->
        if fits?(0, 0, ty), do: {:ok, {:int, 0, 0, ty}}, else: :error

      has_rel?(env, :lt, bname, aname) ->
        lo = max(1, alo - bhi)
        hi = ahi - blo
        if fits?(lo, hi, ty), do: {:ok, {:int, lo, hi, ty}}, else: :error

      has_rel?(env, :le, bname, aname) ->
        lo = max(0, alo - bhi)
        hi = ahi - blo
        if fits?(lo, hi, ty), do: {:ok, {:int, lo, hi, ty}}, else: :error

      true ->
        interval_arith("-", alo, ahi, blo, bhi, ty)
    end
  end

  defp interval_arith(op, alo, ahi, blo, bhi, ty) do
    {lo, hi} =
      case op do
        "+" ->
          {alo + blo, ahi + bhi}

        "-" ->
          {alo - bhi, ahi - blo}

        "*" ->
          corners = [alo * blo, alo * bhi, ahi * blo, ahi * bhi]
          {Enum.min(corners), Enum.max(corners)}
      end

    if fits?(lo, hi, ty), do: {:ok, {:int, lo, hi, ty}}, else: :error
  end

  # Check the elaborated IR body under the refined intervals.
  defp check_ir_body({:nat_prim, :plus}, [{a, _, :nat}, {b, _, :nat}], :nat, env, _book) do
    with {:int, alo, ahi, :nat} <- Map.get(env, a),
         {:int, blo, bhi, :nat} <- Map.get(env, b),
         {:ok, _} <- interval_arith("+", alo, ahi, blo, bhi, :nat) do
      :ok
    else
      _ -> :error
    end
  end

  defp check_ir_body({:nat_prim, :times}, [{a, _, :nat}, {b, _, :nat}], :nat, env, _book) do
    with {:int, alo, ahi, :nat} <- Map.get(env, a),
         {:int, blo, bhi, :nat} <- Map.get(env, b),
         {:ok, _} <- interval_arith("*", alo, ahi, blo, bhi, :nat) do
      :ok
    else
      _ -> :error
    end
  end

  defp check_ir_body({:nat_prim, _}, _params, _ret, _env, _book), do: :error

  defp check_ir_body(ir, _params, ret, env, _book) do
    case ir_interval(ir, env) do
      {:ok, :bool} when ret == :wbool -> :ok
      {:ok, {:int, lo, hi, ^ret}} -> if(fits?(lo, hi, ret), do: :ok, else: :error)
      _ -> :error
    end
  end

  defp ir_interval({:var, name}, env) do
    case Map.get(env, name) do
      nil -> :error
      :slice -> {:ok, :slice}
      val -> {:ok, val}
    end
  end

  defp ir_interval(:ze, _env), do: {:ok, {:int, 0, 0, :nat}}

  defp ir_interval({:nat, n}, _env) when is_integer(n) and n >= 0 and n <= @u64_max do
    {:ok, {:int, n, n, :nat}}
  end

  defp ir_interval({:su, u}, env) do
    with {:ok, {:int, lo, hi, :nat}} <- ir_interval(u, env) do
      interval_arith("+", lo, hi, 1, 1, :nat)
    end
  end

  defp ir_interval({:let, name, _lay, _g, val, body}, env) do
    with {:ok, v} <- ir_interval(val, env) do
      ir_interval(body, env |> drop_rel(name) |> Map.put(name, v))
    end
  end

  defp ir_interval({:blen, {:var, name}}, env) do
    case Map.get(env, name) do
      :slice -> {:ok, {:int, 0, @u64_max, :u64}}
      _ -> :error
    end
  end

  defp ir_interval({:wrd, _k, true, []}, _env), do: {:ok, :bool}
  defp ir_interval({:wrd, _k, false, []}, _env), do: {:ok, :bool}

  defp ir_interval({:wrd, k, {:lit, k, n}, []}, _env) when k in @word_lays do
    val = signed(k, Muro.Word.residue(k, n))
    if fits?(val, val, k), do: {:ok, {:int, val, val, k}}, else: :error
  end

  defp ir_interval({:wrd, k, {:of, k}, [{:nat, n}]}, _env) when k in @word_lays do
    val = signed(k, Muro.Word.residue(k, n))
    if fits?(val, val, k), do: {:ok, {:int, val, val, k}}, else: :error
  end

  defp ir_interval({:wrd, k, :sub, [{:var, aname} = a, {:var, bname} = b]}, env)
       when k in @word_lays do
    with {:ok, {:int, alo, ahi, ^k}} <- ir_interval(a, env),
         {:ok, {:int, blo, bhi, ^k}} <- ir_interval(b, env) do
      rel_sub_interval(aname, bname, alo, ahi, blo, bhi, k, env)
    else
      _ -> :error
    end
  end

  defp ir_interval({:wrd, k, op, [a, b]}, env)
       when k in @word_lays and op in [:add, :sub, :mul] do
    sym = %{add: "+", sub: "-", mul: "*"}

    with {:ok, {:int, alo, ahi, ^k}} <- ir_interval(a, env),
         {:ok, {:int, blo, bhi, ^k}} <- ir_interval(b, env) do
      interval_arith(sym[op], alo, ahi, blo, bhi, k)
    else
      _ -> :error
    end
  end

  defp ir_interval({:wrd, k, op, [a, b]}, env) when k in @word_lays and op in [:eq, :lt, :le] do
    with {:ok, {:int, _, _, ^k}} <- ir_interval(a, env),
         {:ok, {:int, _, _, ^k}} <- ir_interval(b, env) do
      {:ok, :bool}
    else
      _ -> :error
    end
  end

  defp ir_interval({:match, scrut, arms}, env) when is_list(arms) do
    ir_wbool_match(scrut, arms, env)
  end

  defp ir_interval({:match, scrut, :wbool, arms}, env) when is_list(arms) do
    ir_wbool_match(scrut, arms, env)
  end

  defp ir_interval({:wrd, k, {:cast, k}, [a]}, env) when k in @word_lays do
    case ir_interval(a, env) do
      {:ok, {:int, lo, hi, _src}} ->
        if fits?(lo, hi, k), do: {:ok, {:int, lo, hi, k}}, else: :error

      _ ->
        :error
    end
  end

  defp ir_interval(_, _env), do: :error

  defp ir_wbool_match(scrut, [{:arm, "wtrue", [], t}, {:arm, "wfalse", [], f}], env) do
    ir_wbool_join(scrut, t, f, env)
  end

  defp ir_wbool_match(scrut, [{:arm, "wfalse", [], f}, {:arm, "wtrue", [], t}], env) do
    ir_wbool_join(scrut, t, f, env)
  end

  defp ir_wbool_match(_, _, _), do: :error

  defp ir_wbool_join(scrut, t, f, env) do
    with {:ok, :bool} <- ir_interval(scrut, env),
         {:ok, vt} <- ir_interval(t, env),
         {:ok, vf} <- ir_interval(f, env) do
      case {vt, vf} do
        {:bool, :bool} ->
          {:ok, :bool}

        {{:int, lo1, hi1, k}, {:int, lo2, hi2, k}} ->
          lo = min(lo1, lo2)
          hi = max(hi1, hi2)
          if fits?(lo, hi, k), do: {:ok, {:int, lo, hi, k}}, else: :error

        _ ->
          :error
      end
    else
      _ -> :error
    end
  end

  defp drop_rel(env, name) do
    case Map.get(env, :__rel__) do
      nil ->
        env

      rels ->
        kept =
          rels
          |> Enum.reject(fn {_kind, l, r} -> l == name or r == name end)
          |> MapSet.new()

        Map.put(env, :__rel__, kept)
    end
  end

  # ---------------------------------------------------------------------
  # Bounded satisfiability witness search for `requires`
  # ---------------------------------------------------------------------

  defp witness?([], _env), do: true

  defp witness?(asts, env) do
    vars = witness_vars(asts, env)

    cond do
      Enum.any?(vars, &is_nil/1) ->
        false

      vars == [] ->
        holds?(asts, %{})

      true ->
        consts = asts |> Enum.flat_map(&consts_of/1) |> Enum.uniq()

        pairs =
          vars
          |> Enum.map(fn var -> {var, candidates(var, consts)} end)
          |> Enum.sort_by(fn {_var, cands} -> -length(cands) end)

        if Enum.any?(pairs, fn {_var, cands} -> cands == [] end) do
          false
        else
          {vars, lists} = Enum.unzip(pairs)
          {found, _left} = walk(vars, lists, %{}, asts, @sat_budget)
          found
        end
    end
  end

  defp witness_vars(asts, env) do
    asts
    |> Enum.flat_map(&mentions/1)
    |> Enum.uniq()
    |> Enum.flat_map(fn name ->
      case Map.get(env, name) do
        nil -> []
        {:int, lo, hi, ty} -> [%{kind: :int, name: name, lo: lo, hi: hi, ty: ty}]
        :bool -> [%{kind: :bool, name: name}]
        :slice -> [%{kind: :slice, name: name, lo: 0, hi: @i64_max}]
        _ -> [nil]
      end
    end)
  end

  defp mentions({:id, name, _}), do: [name]
  defp mentions({:slen, name}), do: [name]
  defp mentions({:cast, _, a}), do: mentions(a)
  defp mentions({:un, _, a}), do: mentions(a)
  defp mentions({:logic, _, a, b}), do: mentions(a) ++ mentions(b)
  defp mentions({:cmp, _, a, b, _}), do: mentions(a) ++ mentions(b)
  defp mentions({:bin, _, a, b, _}), do: mentions(a) ++ mentions(b)
  defp mentions(_), do: []

  defp consts_of({:num, n, _}), do: [n]
  defp consts_of({:cast, _, a}), do: consts_of(a)
  defp consts_of({:un, _, a}), do: consts_of(a)
  defp consts_of({:logic, _, a, b}), do: consts_of(a) ++ consts_of(b)
  defp consts_of({:cmp, _, a, b, _}), do: consts_of(a) ++ consts_of(b)
  defp consts_of({:bin, _, a, b, _}), do: consts_of(a) ++ consts_of(b)
  defp consts_of(_), do: []

  defp candidates(%{kind: :bool}, _consts), do: [true, false]

  defp candidates(%{lo: lo, hi: hi}, consts) do
    near =
      consts
      |> Enum.flat_map(fn c -> [c - 1, c, c + 1] end)
      |> Enum.sort_by(&abs/1)

    [0, 1, 2, -1, lo, hi, lo + div(hi - lo, 2)]
    |> Kernel.++(near)
    |> Enum.filter(&(&1 >= lo and &1 <= hi))
    |> Enum.uniq()
    |> Enum.take(@sat_per_var)
  end

  defp walk([], [], acc, asts, budget) when budget > 0 do
    {holds?(asts, acc), budget - 1}
  end

  defp walk([], [], _acc, _asts, _budget), do: {false, 0}

  defp walk([var | vars], [cands | lists], acc, asts, budget) do
    Enum.reduce_while(cands, {false, budget}, fn cand, {_found, left} ->
      if left <= 0 do
        {:halt, {false, 0}}
      else
        acc = Map.put(acc, var.name, place(var, cand))

        case walk(vars, lists, acc, asts, left) do
          {true, _left} -> {:halt, {true, 0}}
          {false, left} -> {:cont, {false, left}}
        end
      end
    end)
  end

  defp place(%{kind: :bool}, v), do: {:bool, v}
  defp place(%{kind: :int, ty: ty}, n), do: {:int, n, ty}
  defp place(%{kind: :slice}, n), do: {:slice, n}

  defp holds?(asts, acc) do
    Enum.all?(asts, fn ast -> ceval(ast, acc) == {:ok, {:bool, true}} end)
  end

  defp ceval({:bool, b}, _acc), do: {:ok, {:bool, b}}

  defp ceval({:id, name, _}, acc) do
    case Map.get(acc, name) do
      nil -> :bad
      val -> {:ok, val}
    end
  end

  defp ceval({:num, n, ty}, _acc) do
    if fits?(n, n, ty), do: {:ok, {:int, n, ty}}, else: :bad
  end

  defp ceval({:slen, name}, acc) do
    case Map.get(acc, name) do
      {:slice, n} when is_integer(n) and n >= 0 -> {:ok, {:int, n, :u64}}
      _ -> :bad
    end
  end

  defp ceval({:cast, k, a}, acc) do
    case ceval(a, acc) do
      {:ok, {:int, n, _}} -> if(fits?(n, n, k), do: {:ok, {:int, n, k}}, else: :bad)
      _ -> :bad
    end
  end

  defp ceval({:un, :not, a}, acc) do
    case ceval(a, acc) do
      {:ok, {:bool, b}} -> {:ok, {:bool, not b}}
      _ -> :bad
    end
  end

  defp ceval({:logic, "∧", a, b}, acc) do
    case ceval(a, acc) do
      {:ok, {:bool, false}} -> {:ok, {:bool, false}}
      {:ok, {:bool, true}} -> ceval(b, acc)
      _ -> :bad
    end
  end

  defp ceval({:logic, "∨", a, b}, acc) do
    case ceval(a, acc) do
      {:ok, {:bool, true}} -> {:ok, {:bool, true}}
      {:ok, {:bool, false}} -> ceval(b, acc)
      _ -> :bad
    end
  end

  defp ceval({:cmp, op, a, b, _k}, acc) do
    with {:ok, {:int, x, _}} <- ceval(a, acc),
         {:ok, {:int, y, _}} <- ceval(b, acc) do
      res =
        case op do
          "≡" -> x == y
          "≢" -> x != y
          "<" -> x < y
          "≤" -> x <= y
          ">" -> x > y
          "≥" -> x >= y
        end

      {:ok, {:bool, res}}
    else
      _ -> :bad
    end
  end

  defp ceval({:bin, op, a, b, ty}, acc) do
    with {:ok, {:int, x, ^ty}} <- ceval(a, acc),
         {:ok, {:int, y, ^ty}} <- ceval(b, acc) do
      n =
        case op do
          "+" -> x + y
          "-" -> x - y
          "*" -> x * y
        end

      if fits?(n, n, ty), do: {:ok, {:int, n, ty}}, else: :bad
    else
      _ -> :bad
    end
  end

  defp ceval(_, _acc), do: :bad
end
