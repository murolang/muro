defmodule Muro.Emit.V.Contracts do
  @moduledoc false

  # Several proofs of one run. The same hypothesis list, in the same
  # order, shares one requires block and keeps every ensures line.
  # A different list is not conjoined. The unique longest list is the
  # one emitted. Two lists of that length emit nothing for the run.
  # A shorter list is not copied under the longer requires.
  #
  # Clauses are attached only when the emitted body is a straight return
  # that stays inside each result type once those requires lines are
  # assumed. A call, or a cast outside the result type, drops the clauses
  # and leaves that default body.

  @value_lays [:u8, :u32, :u64, :i64, :nat]
  @param_lays [:u8, :u32, :u64, :i64, :wbool, :nat, :slice]
  @word_lays [:u8, :u32, :u64, :i64]
  @unsigned [:u8, :u32, :u64]
  @blocked ["requires", "ensures", "result"]
  @i32_max 2_147_483_647
  @i32_min -2_147_483_648
  @i64_sign 9_223_372_036_854_775_808
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807
  @u64_max 18_446_744_073_709_551_615

  @doc false
  def collect(book) when is_list(book) do
    reached = axiom_reached(book)
    runs = runs_of(book)

    book
    |> Enum.flat_map(&candidate(&1, runs, reached))
    |> Enum.group_by(& &1.run)
    |> Enum.reduce(%{}, fn {name, cands}, acc ->
      case choose(cands) do
        nil -> acc
        spec -> Map.put(acc, name, spec)
      end
    end)
  end

  @doc false
  def lines(%{hyps: hyps, conclusions: conclusions}, env, params, ret)
      when is_map(env) and is_list(params) do
    vnames = Enum.map(params, &elem(&1, 0))
    lays = Enum.map(params, &elem(&1, 1))

    cond do
      Enum.any?(vnames, &(&1 in @blocked)) ->
        []

      ret not in @value_lays and ret != :wbool ->
        []

      Enum.any?(lays, &(&1 not in @param_lays)) ->
        []

      true ->
        render(hyps, conclusions, env, ret)
    end
  end

  def lines(_, _, _, _), do: []

  @doc false
  # `body` is the text inside the function, as emitted. `lines` are the
  # clause texts. A call is not provable: v verify reads an unannotated
  # callee as an arbitrary value of its result type. A cast is provable
  # when every value allowed by the requires lines fits in the target.
  def provable?(body, lines, params, ret)
      when is_binary(body) and is_list(lines) and is_list(params) do
    with {:ok, env} <- base_env(params),
         {:ok, reqs, enss} <- clause_texts(lines),
         {:ok, env} <- refine(reqs, env),
         :ok <- each_ok(reqs, &check_req(&1, env)),
         :ok <- check_body(body, env),
         :ok <- each_ok(enss, &check_ens(&1, env, ret)) do
      true
    else
      _ -> false
    end
  end

  defp render(hyps, conclusions, env, ret) do
    reqs = Enum.map(hyps, &req_line(&1, env))
    enss = Enum.map(conclusions, &ens_line(&1, env, ret))

    if Enum.any?(reqs ++ enss, &is_nil/1) do
      []
    else
      reqs ++ Enum.uniq(enss)
    end
  end

  defp req_line({:yes, term}, env) do
    case translate(term, env, :cast) do
      {:ok, %{text: text}, :wbool} -> "requires " <> text
      _ -> nil
    end
  end

  defp req_line({:no, term}, env) do
    case translate(term, env, :cast) do
      {:ok, %{text: text}, :wbool} -> "requires !(" <> text <> ")"
      _ -> nil
    end
  end

  defp req_line(_, _), do: nil

  defp ens_line({:bool, true}, _env, :wbool), do: "ensures result"
  defp ens_line({:bool, false}, _env, :wbool), do: "ensures !result"

  defp ens_line({:eq, term}, env, ret) when ret in @value_lays do
    case translate(term, env, :cast) do
      {:ok, %{text: text}, ^ret} -> "ensures result == " <> text
      _ -> nil
    end
  end

  defp ens_line(_, _, _), do: nil

  defp choose(cands) do
    groups = Enum.group_by(cands, & &1.hyps)

    ranked =
      Enum.map(groups, fn {hyps, items} -> {length(hyps), items} end)

    max = ranked |> Enum.map(&elem(&1, 0)) |> Enum.max()
    winners = Enum.filter(ranked, fn {n, _} -> n == max end)

    case winners do
      [{_, items}] ->
        %{
          hyps: hd(items).hyps,
          conclusions: items |> Enum.flat_map(& &1.conclusions) |> Enum.uniq()
        }

      _ ->
        nil
    end
  end

  defp candidate(d, runs, reached) do
    with true <- evidence?(d),
         true <- not hole?(Map.get(d, :type)) and not hole?(Map.get(d, :body)),
         true <- empty?(Map.get(reached, d.name)),
         {:ok, params, hyps, ty, lhs, rhs} <- peel(Map.get(d, :type)),
         {:ok, lay} <- lay_of(ty),
         {:ok, fname} <- fname_of(lhs),
         true <- lhs_ok?(lhs, fname, params),
         true <- once?(d.type, fname),
         %{params: ^params, ret: ^lay} <- Map.get(runs, fname),
         true <- hyps_ok?(hyps, params),
         {:ok, concl} <- conclusion(lay, rhs, params) do
      [%{run: fname, hyps: hyps, conclusions: [concl]}]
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
    is_map(d) and is_binary(Map.get(d, :name)) and Map.get(d, :mode) == :run and
      Map.get(d, :kind) != :axiom and Map.get(d, :export, true) != false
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

  defp conclusion(:wbool, rhs, _params) do
    case strip(rhs) do
      {:word, true, []} -> {:ok, {:bool, true}}
      {:word, false, []} -> {:ok, {:bool, false}}
      _ -> :error
    end
  end

  defp conclusion(lay, rhs, params) when lay in @value_lays do
    case translate(rhs, env_of(params), :cast) do
      {:ok, _, ^lay} -> {:ok, {:eq, rhs}}
      _ -> :error
    end
  end

  defp conclusion(_, _, _), do: :error

  defp hyps_ok?(hyps, params) do
    env = env_of(params)

    Enum.all?(hyps, fn {_pol, term} ->
      match?({:ok, _, :wbool}, translate(term, env, :cast))
    end)
  end

  defp env_of(params), do: Map.new(params, fn {name, lay} -> {name, {name, lay}} end)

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

  defp axiom_reached(book) do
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

  defp translate({:ann, t, _}, env, mode), do: translate(t, env, mode)
  defp translate({:app, _, _}, _env, _mode), do: :error

  defp translate({:var, name}, env, _mode) when is_binary(name) do
    case Map.get(env, name) do
      {v, lay} when lay in [:u8, :u32, :u64, :i64, :wbool, :nat] ->
        {:ok, %{text: v, prec: 100}, lay}

      _ ->
        :error
    end
  end

  defp translate({:def, name}, env, mode) when is_binary(name) do
    translate({:var, name}, env, mode)
  end

  defp translate({:word, true, []}, _env, _mode),
    do: {:ok, %{text: "true", prec: 100}, :wbool}

  defp translate({:word, false, []}, _env, _mode),
    do: {:ok, %{text: "false", prec: 100}, :wbool}

  defp translate({:word, {:of, k}, args}, _env, mode) when k in @word_lays do
    case nat_payload(args) do
      {:ok, n} -> {:ok, %{text: lit_text(k, n, mode), prec: 100}, k}
      :error -> :error
    end
  end

  defp translate({:word, op, [a, b]}, env, _mode) when op in [:add, :sub, :mul] do
    sym = %{add: "+", sub: "-", mul: "*"}
    prec = if op == :mul, do: 80, else: 70

    case same(a, b, env, @word_lays) do
      {:ok, na, nb, k} ->
        {:ok, %{text: infix(na, sym[op], prec, nb), prec: prec}, k}

      :error ->
        :error
    end
  end

  defp translate({:word, op, [a, b]}, env, _mode) when op in [:eq, :lt, :le] do
    sym = %{eq: "==", lt: "<", le: "<="}

    case same(a, b, env, @word_lays) do
      {:ok, na, nb, _} ->
        {:ok, %{text: infix(na, sym[op], 20, nb), prec: 20}, :wbool}

      :error ->
        :error
    end
  end

  defp translate({:word, op, [a, b]}, env, _mode) when op in [:and, :or, :xor] do
    case same(a, b, env, @unsigned) do
      {:ok, na, nb, k} ->
        {sym, prec} = bit_op(op)
        {:ok, %{text: infix(na, sym, prec, nb), prec: prec}, k}

      :error ->
        bool_op(op, a, b, env)
    end
  end

  defp translate({:word, :not, [a]}, env, _mode) do
    case translate(a, env, :cast) do
      {:ok, node, :wbool} ->
        {:ok, %{text: unary("!", node), prec: 90}, :wbool}

      {:ok, node, k} when k in @unsigned ->
        {:ok, %{text: unary("~", node), prec: 90}, k}

      _ ->
        :error
    end
  end

  defp translate({:word, op, [a, n]}, env, _mode) when op in [:shl, :shr] do
    with {:ok, node, k} when k in @word_lays <- translate(a, env, :cast),
         {:ok, count} <- nat_of(n),
         true <- count >= 0 and count < Muro.Word.bits(k) do
      sym = if op == :shl, do: "<<", else: ">>"
      text = paren(node, 60) <> " " <> sym <> " " <> Integer.to_string(count)
      {:ok, %{text: text, prec: 60}, k}
    else
      _ -> :error
    end
  end

  defp translate({:word, {:cast, k}, [a]}, env, _mode) when k in @unsigned do
    case translate(a, env, :cast) do
      {:ok, node, src} ->
        if src in @unsigned and rank(src) <= rank(k) do
          {:ok, %{text: "#{k}(#{node.text})", prec: 100}, k}
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp translate({:xlen, {:var, name}}, env, _mode) when is_binary(name) do
    case Map.get(env, name) do
      {v, :slice} -> {:ok, %{text: "u64(#{v}.len)", prec: 100}, :u64}
      _ -> :error
    end
  end

  defp translate({:xlen, {:def, name}}, env, mode) when is_binary(name) do
    translate({:xlen, {:var, name}}, env, mode)
  end

  defp translate(_, _, _), do: :error

  defp same(a, b, env, kinds) do
    with {:ok, na, ka} <- translate(a, env, :cast),
         mode = if(ident?(na.text), do: :bare, else: :cast),
         {:ok, nb, kb} <- translate(b, env, mode),
         true <- ka == kb and ka in kinds do
      {:ok, na, nb, ka}
    else
      _ -> :error
    end
  end

  defp bool_op(:and, a, b, env), do: bool_bin(a, b, env, "&&", 10)
  defp bool_op(:or, a, b, env), do: bool_bin(a, b, env, "||", 5)
  defp bool_op(_, _, _, _), do: :error

  defp bool_bin(a, b, env, sym, prec) do
    case same(a, b, env, [:wbool]) do
      {:ok, na, nb, _} ->
        {:ok, %{text: infix(na, sym, prec, nb), prec: prec}, :wbool}

      :error ->
        :error
    end
  end

  defp bit_op(:and), do: {"&", 50}
  defp bit_op(:or), do: {"|", 30}
  defp bit_op(:xor), do: {"^", 40}

  defp infix(left, op, prec, right) do
    paren(left, prec) <> " " <> op <> " " <> paren_right(right, prec)
  end

  defp paren(%{prec: p, text: text}, min) when p < min, do: "(" <> text <> ")"
  defp paren(%{text: text}, _min), do: text

  defp paren_right(%{prec: p, text: text}, prec) when p <= prec, do: "(" <> text <> ")"
  defp paren_right(%{text: text}, _prec), do: text

  defp unary(op, %{prec: p, text: text}) when p >= 90, do: op <> text
  defp unary(op, %{text: text}), do: op <> "(" <> text <> ")"

  defp ident?(text), do: text =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/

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

  defp lit_text(k, n, mode) do
    n = Muro.Word.residue(k, n)
    signed = signed(k, n)

    cond do
      mode == :bare and signed >= @i32_min and signed <= @i32_max ->
        Integer.to_string(signed)

      # v verify accepts a signed i64 literal, including the minimum
      # i64(-9223372036854775808). It rejects i64(u64(N)) once N >= 2^63.
      k == :i64 and signed < 0 ->
        "i64(#{signed})"

      true ->
        "#{k}(#{n})"
    end
  end

  defp signed(:i64, n) when n >= @i64_sign, do: n - Muro.Word.modulus(:i64)
  defp signed(_k, n), do: n

  defp rank(:u8), do: 0
  defp rank(:u32), do: 1
  defp rank(:u64), do: 2

  defp clause_texts(lines) do
    Enum.reduce_while(lines, {:ok, [], []}, fn line, {:ok, reqs, enss} ->
      case line do
        "requires " <> text -> {:cont, {:ok, reqs ++ [text], enss}}
        "ensures " <> text -> {:cont, {:ok, reqs, enss ++ [text]}}
        _ -> {:halt, :error}
      end
    end)
  end

  defp each_ok(items, fun) do
    if Enum.all?(items, &(fun.(&1) == :ok)), do: :ok, else: :error
  end

  defp base_env(params) do
    Enum.reduce_while(params, {:ok, %{}}, fn {name, lay}, {:ok, env} ->
      case initial(lay) do
        :error -> {:halt, :error}
        val -> {:cont, {:ok, Map.put(env, name, val)}}
      end
    end)
  end

  defp initial(:u8), do: {:int, 0, 255, :u8}
  defp initial(:u16), do: {:int, 0, 65_535, :u16}
  defp initial(:u32), do: {:int, 0, 4_294_967_295, :u32}
  defp initial(:u64), do: {:int, 0, @u64_max, :u64}
  defp initial(:nat), do: {:int, 0, @u64_max, :u64}
  defp initial(:i8), do: {:int, -128, 127, :i8}
  defp initial(:i16), do: {:int, -32_768, 32_767, :i16}
  defp initial(:i32), do: {:int, @i32_min, @i32_max, :i32}
  defp initial(:i64), do: {:int, @i64_min, @i64_max, :i64}
  defp initial(:wbool), do: :bool
  defp initial(:slice), do: :slice
  defp initial(_), do: :error

  defp refine(reqs, env) do
    Enum.reduce_while(reqs, {:ok, env}, fn text, {:ok, env} ->
      case parse(text) do
        {:ok, ast} ->
          case apply_bound(ast, env) do
            :none -> {:cont, {:ok, env}}
            {:ok, env} -> {:cont, {:ok, env}}
            _ -> {:halt, :error}
          end

        :error ->
          {:halt, :error}
      end
    end)
  end

  defp apply_bound({:un, "!", inner}, env) do
    case cmp_ends(inner) do
      {:ok, op, left, right} ->
        case flip(op) do
          nil -> :none
          op -> apply_cmp(op, left, right, env)
        end

      :no ->
        :none
    end
  end

  defp apply_bound(ast, env) do
    case cmp_ends(ast) do
      {:ok, op, left, right} -> apply_cmp(op, left, right, env)
      :no -> :none
    end
  end

  defp cmp_ends({:bin, op, left, right}) when op in ["<", "<=", ">", ">=", "=="],
    do: {:ok, op, left, right}

  defp cmp_ends(_), do: :no

  defp apply_cmp(op, {:id, name}, right, env) do
    tighten(op, name, right, env)
  end

  defp apply_cmp(op, left, {:id, name}, env) do
    case flip_side(op) do
      nil -> :none
      op -> tighten(op, name, left, env)
    end
  end

  defp apply_cmp(_, _, _, _), do: :none

  defp tighten(op, name, const, env) do
    case Map.get(env, name) do
      {:int, _, _, ty} = cur ->
        case const_value(const, env, ty) do
          {:ok, n} ->
            case op do
              "<" -> put_hi(env, name, cur, n - 1)
              "<=" -> put_hi(env, name, cur, n)
              ">" -> put_lo(env, name, cur, n + 1)
              ">=" -> put_lo(env, name, cur, n)
              "==" -> put_eq(env, name, cur, n)
              _ -> :none
            end

          :bad ->
            :bad

          :no ->
            :none
        end

      _ ->
        :none
    end
  end

  defp const_value(ast, env, ty) do
    case eval(ast, env) do
      {:int, n, n, :unt} -> if(fits?(n, n, ty), do: {:ok, n}, else: :bad)
      {:int, n, n, ^ty} -> {:ok, n}
      {:int, n, n, _} when is_integer(n) -> :bad
      :error -> :bad
      _ -> :no
    end
  end

  defp put_hi(env, name, {:int, lo, hi, ty}, cap) do
    hi = min(hi, cap)
    if lo <= hi, do: {:ok, Map.put(env, name, {:int, lo, hi, ty})}, else: :empty
  end

  defp put_lo(env, name, {:int, lo, hi, ty}, cap) do
    lo = max(lo, cap)
    if lo <= hi, do: {:ok, Map.put(env, name, {:int, lo, hi, ty})}, else: :empty
  end

  defp put_eq(env, name, cur, n) do
    case put_lo(env, name, cur, n) do
      {:ok, env} -> put_hi(env, name, Map.fetch!(env, name), n)
      other -> other
    end
  end

  defp flip("<"), do: ">="
  defp flip("<="), do: ">"
  defp flip(">"), do: "<="
  defp flip(">="), do: "<"
  defp flip(_), do: nil

  defp flip_side("<"), do: ">"
  defp flip_side("<="), do: ">="
  defp flip_side(">"), do: "<"
  defp flip_side(">="), do: "<="
  defp flip_side("=="), do: "=="
  defp flip_side(_), do: nil

  defp check_req(text, env) do
    case parse(text) do
      {:ok, ast} -> if(eval(ast, env) == :bool, do: :ok, else: :error)
      :error -> :error
    end
  end

  defp check_ens("result", _env, :wbool), do: :ok
  defp check_ens("!result", _env, :wbool), do: :ok

  defp check_ens("result == " <> text, env, ret) do
    case parse(text) do
      {:ok, ast} ->
        case eval(ast, env) do
          {:int, _, _, ty} -> if(ty == ret_ty(ret), do: :ok, else: :error)
          _ -> :error
        end

      :error ->
        :error
    end
  end

  defp check_ens(_, _, _), do: :error

  defp ret_ty(:nat), do: :u64
  defp ret_ty(k) when k in [:u8, :u32, :u64, :i64], do: k
  defp ret_ty(_), do: :error

  defp check_body(text, env) do
    lines =
      text
      |> String.split("\n")
      |> Enum.map(&String.trim/1)
      |> Enum.reject(&(&1 == ""))

    case Enum.split(lines, -1) do
      {lets, ["return " <> expr]} ->
        case bind_lets(lets, env) do
          {:ok, env} ->
            case eval_text(expr, env) do
              :error -> :error
              :slice -> :error
              _ -> :ok
            end

          _ ->
            :error
        end

      _ ->
        :error
    end
  end

  defp bind_lets(lets, env) do
    Enum.reduce_while(lets, {:ok, env}, fn line, {:ok, env} ->
      case String.split(line, " := ", parts: 2) do
        [name, expr] ->
          if name =~ ~r/^[A-Za-z_][A-Za-z0-9_]*$/ do
            case eval_text(expr, env) do
              :error -> {:halt, :error}
              :slice -> {:halt, :error}
              val -> {:cont, {:ok, Map.put(env, name, val)}}
            end
          else
            {:halt, :error}
          end

        _ ->
          {:halt, :error}
      end
    end)
  end

  defp eval_text(text, env) do
    case parse(text) do
      {:ok, ast} -> eval(ast, env)
      :error -> :error
    end
  end

  defp eval({:id, "true"}, _env), do: :bool
  defp eval({:id, "false"}, _env), do: :bool

  defp eval({:id, name}, env) do
    case Map.get(env, name) do
      nil -> :error
      val -> val
    end
  end

  defp eval({:num, n}, _env), do: {:int, n, n, :unt}

  defp eval({:un, "!", a}, env) do
    if eval(a, env) == :bool, do: :bool, else: :error
  end

  defp eval({:un, "-", a}, env) do
    case eval(a, env) do
      {:int, lo, hi, :unt} ->
        {:int, -hi, -lo, :unt}

      {:int, lo, hi, ty} when ty in [:i8, :i16, :i32, :i64] ->
        nlo = -hi
        nhi = -lo
        if fits?(nlo, nhi, ty), do: {:int, nlo, nhi, ty}, else: :error

      _ ->
        :error
    end
  end

  defp eval({:un, "~", a}, env) do
    case eval(a, env) do
      {:int, _, _, ty} when ty != :unt -> span(ty)
      _ -> :error
    end
  end

  defp eval({:field, {:id, name}, "len"}, env) do
    case Map.get(env, name) do
      :slice -> {:int, 0, @i64_max, :i64}
      _ -> :error
    end
  end

  defp eval({:field, _, _}, _env), do: :error

  defp eval({:call, name, [arg]}, env) do
    case cast_ty(name) do
      nil ->
        :error

      ty ->
        case eval(arg, env) do
          {:int, lo, hi, _} ->
            if fits?(lo, hi, ty), do: {:int, lo, hi, ty}, else: :error

          _ ->
            :error
        end
    end
  end

  defp eval({:call, _, _}, _env), do: :error

  defp eval({:bin, op, a, b}, env) do
    left = eval(a, env)
    right = eval(b, env)

    cond do
      op in ["&&", "||"] ->
        if left == :bool and right == :bool, do: :bool, else: :error

      op in ["<", "<=", ">", ">=", "==", "!="] ->
        case unify(left, right) do
          {:ok, _, _} -> :bool
          :error -> :error
        end

      op in ["+", "-", "*"] ->
        case unify(left, right) do
          {:ok, x, y} -> arith(x, y, op)
          :error -> :error
        end

      op in ["&", "|", "^"] ->
        case unify(left, right) do
          {:ok, {:int, _, _, ty}, {:int, _, _, ty}} when ty != :unt -> span(ty)
          _ -> :error
        end

      true ->
        :error
    end
  end

  defp eval(_, _env), do: :error

  defp unify({:int, alo, ahi, :unt}, {:int, blo, bhi, ty}) when ty != :unt do
    if fits?(alo, ahi, ty),
      do: {:ok, {:int, alo, ahi, ty}, {:int, blo, bhi, ty}},
      else: :error
  end

  defp unify({:int, alo, ahi, ty}, {:int, blo, bhi, :unt}) when ty != :unt do
    if fits?(blo, bhi, ty),
      do: {:ok, {:int, alo, ahi, ty}, {:int, blo, bhi, ty}},
      else: :error
  end

  defp unify({:int, _, _, ty} = x, {:int, _, _, ty} = y) when ty != :unt, do: {:ok, x, y}
  defp unify(_, _), do: :error

  defp arith({:int, alo, ahi, ty}, {:int, blo, bhi, ty}, op) when ty != :unt do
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

    if fits?(lo, hi, ty), do: {:int, lo, hi, ty}, else: :error
  end

  defp arith(_, _, _), do: :error

  defp span(ty) do
    case bounds(ty) do
      {lo, hi} when lo <= hi -> {:int, lo, hi, ty}
      _ -> :error
    end
  end

  defp fits?(lo, hi, ty) when lo <= hi do
    {a, b} = bounds(ty)
    a <= lo and hi <= b
  end

  defp fits?(_, _, _), do: false

  defp bounds(:u8), do: {0, 255}
  defp bounds(:u16), do: {0, 65_535}
  defp bounds(:u32), do: {0, 4_294_967_295}
  defp bounds(:u64), do: {0, @u64_max}
  defp bounds(:i8), do: {-128, 127}
  defp bounds(:i16), do: {-32_768, 32_767}
  defp bounds(:i32), do: {@i32_min, @i32_max}
  defp bounds(:i64), do: {@i64_min, @i64_max}
  defp bounds(_), do: {1, 0}

  defp cast_ty("u8"), do: :u8
  defp cast_ty("u16"), do: :u16
  defp cast_ty("u32"), do: :u32
  defp cast_ty("u64"), do: :u64
  defp cast_ty("i8"), do: :i8
  defp cast_ty("i16"), do: :i16
  defp cast_ty("i32"), do: :i32
  defp cast_ty("i64"), do: :i64
  defp cast_ty(_), do: nil

  defp parse(text) when is_binary(text) do
    try do
      case parse_or(tokenize(text)) do
        {ast, []} -> {:ok, ast}
        _ -> :error
      end
    catch
      :parse -> :error
    end
  end

  defp tokenize(bin), do: tokenize(bin, [])
  defp tokenize(<<>>, acc), do: Enum.reverse(acc)
  defp tokenize(<<c, rest::binary>>, acc) when c in [?\s, ?\t, ?\n, ?\r], do: tokenize(rest, acc)
  defp tokenize("<<" <> rest, acc), do: tokenize(rest, ["<<" | acc])
  defp tokenize(">>" <> rest, acc), do: tokenize(rest, [">>" | acc])
  defp tokenize("<=" <> rest, acc), do: tokenize(rest, ["<=" | acc])
  defp tokenize(">=" <> rest, acc), do: tokenize(rest, [">=" | acc])
  defp tokenize("==" <> rest, acc), do: tokenize(rest, ["==" | acc])
  defp tokenize("!=" <> rest, acc), do: tokenize(rest, ["!=" | acc])
  defp tokenize("&&" <> rest, acc), do: tokenize(rest, ["&&" | acc])
  defp tokenize("||" <> rest, acc), do: tokenize(rest, ["||" | acc])

  defp tokenize(<<c, rest::binary>>, acc) when c in ?0..?9 do
    {n, rest} = take_num(rest, c - ?0)
    tokenize(rest, [{:num, n} | acc])
  end

  defp tokenize(<<c, rest::binary>>, acc)
       when c in ?A..?Z or c in ?a..?z or c == ?_ do
    {name, rest} = take_id(rest, [c])
    tokenize(rest, [{:id, name} | acc])
  end

  defp tokenize(<<c, rest::binary>>, acc)
       when c in ~c"()[]+-*/%&|^~!<>=.," do
    tokenize(rest, [<<c>> | acc])
  end

  defp tokenize(_, _), do: throw(:parse)

  defp take_num(<<c, rest::binary>>, n) when c in ?0..?9, do: take_num(rest, n * 10 + (c - ?0))
  defp take_num(rest, n), do: {n, rest}

  defp take_id(<<c, rest::binary>>, acc)
       when c in ?A..?Z or c in ?a..?z or c in ?0..?9 or c == ?_ do
    take_id(rest, [c | acc])
  end

  defp take_id(rest, acc), do: {acc |> Enum.reverse() |> List.to_string(), rest}

  defp parse_or(ts) do
    {left, ts} = parse_and(ts)
    parse_or_r(left, ts)
  end

  defp parse_or_r(left, ["||" | ts]) do
    {right, ts} = parse_and(ts)
    parse_or_r({:bin, "||", left, right}, ts)
  end

  defp parse_or_r(left, ts), do: {left, ts}

  defp parse_and(ts) do
    {left, ts} = parse_cmp(ts)
    parse_and_r(left, ts)
  end

  defp parse_and_r(left, ["&&" | ts]) do
    {right, ts} = parse_cmp(ts)
    parse_and_r({:bin, "&&", left, right}, ts)
  end

  defp parse_and_r(left, ts), do: {left, ts}

  defp parse_cmp(ts) do
    {left, ts} = parse_bor(ts)

    case ts do
      [op | rest] when op in ["==", "!=", "<", "<=", ">", ">="] ->
        {right, rest} = parse_bor(rest)
        {{:bin, op, left, right}, rest}

      _ ->
        {left, ts}
    end
  end

  defp parse_bor(ts), do: parse_left(ts, &parse_bxor/1, "|")
  defp parse_bxor(ts), do: parse_left(ts, &parse_band/1, "^")
  defp parse_band(ts), do: parse_left(ts, &parse_shift/1, "&")
  defp parse_shift(ts), do: parse_left(ts, &parse_add/1, ["<<", ">>"])
  defp parse_add(ts), do: parse_left(ts, &parse_mul/1, ["+", "-"])
  defp parse_mul(ts), do: parse_left(ts, &parse_unary/1, ["*", "/", "%"])

  defp parse_left(ts, next, ops) do
    {left, ts} = next.(ts)
    parse_left_r(left, ts, next, ops)
  end

  defp parse_left_r(left, [op | ts], next, ops) do
    if op_in?(op, ops) do
      {right, ts} = next.(ts)
      parse_left_r({:bin, op, left, right}, ts, next, ops)
    else
      {left, [op | ts]}
    end
  end

  defp parse_left_r(left, ts, _next, _ops), do: {left, ts}

  defp op_in?(op, ops) when is_list(ops), do: op in ops
  defp op_in?(op, op) when is_binary(op), do: true
  defp op_in?(_, _), do: false

  defp parse_unary(["!" | ts]) do
    {ast, ts} = parse_unary(ts)
    {{:un, "!", ast}, ts}
  end

  defp parse_unary(["~" | ts]) do
    {ast, ts} = parse_unary(ts)
    {{:un, "~", ast}, ts}
  end

  defp parse_unary(["-" | ts]) do
    {ast, ts} = parse_unary(ts)
    {{:un, "-", ast}, ts}
  end

  defp parse_unary(ts), do: parse_primary(ts)

  defp parse_primary([{:id, name}, "(" | ts]) do
    {args, ts} = parse_args(ts)
    postfix({:call, name, args}, ts)
  end

  defp parse_primary(["(" | ts]) do
    {ast, ts} = parse_or(ts)
    ts = close(ts)
    postfix(ast, ts)
  end

  defp parse_primary([{:id, name} | ts]), do: postfix({:id, name}, ts)
  defp parse_primary([{:num, n} | ts]), do: {{:num, n}, ts}
  defp parse_primary(_), do: throw(:parse)

  defp postfix(ast, [".", {:id, field} | ts]), do: postfix({:field, ast, field}, ts)
  defp postfix(ast, ts), do: {ast, ts}

  defp parse_args([")" | ts]), do: {[], ts}

  defp parse_args(ts) do
    {ast, ts} = parse_or(ts)

    case ts do
      ["," | rest] ->
        {more, rest} = parse_args(rest)
        {[ast | more], rest}

      [")" | rest] ->
        {[ast], rest}

      _ ->
        throw(:parse)
    end
  end

  defp close([")" | ts]), do: ts
  defp close(_), do: throw(:parse)
end
