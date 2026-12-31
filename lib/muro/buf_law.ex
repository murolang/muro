defmodule Muro.BufLaw do
  @moduledoc false

  # Evidence laws for fixed-length word buffers (`Buf E`), mirroring the
  # theorems proved under `--safe` in `agda/Muro/Buf.agda`:
  #   - `bufLen-pair`: `bufLen b ≡ (fst (bufLen b), b)`
  #   - `bufGet-pair`: `bufGet b i ≡ (fst (bufGet b i), b)`
  #   - `bufSwap-eq`: `bufSwap b i v ≡ (fst (bufGet b i), bufSet b i v)`
  #   - `len-set`: `fst (bufLen (bufSet b i v)) ≡ fst (bufLen b)`
  #   - `get-set-same`: `Le (suc (toNat i)) (toNat (fst (bufLen b))) -> fst (bufGet (bufSet b i v) i) ≡ wsome v`
  #   - `get-set-other`: `({toNat i ≡ toNat j : Nat} -> Empty) -> fst (bufGet (bufSet b i v) j) ≡ fst (bufGet b j)`
  #   - `get-idx-cong`: `{toNat i ≡ toNat j : Nat} -> fst (bufGet b i) ≡ fst (bufGet b j)`
  #   - `get-oob`: `Le (toNat (fst (bufLen b))) (toNat i) -> fst (bufGet b i) ≡ wnone`
  #   - `set-oob`: `Le (toNat (fst (bufLen b))) (toNat i) -> bufSet b i v ≡ b`
  #   - `withBuf-elim`: elimination principle for `withBuf E n init R f`
  #
  # `Le` is accepted only as the standard definition from `std:le.muro`,
  # matching `Muro.WordLink`. `blaw` is refused in `run` mode and erased
  # before IR elaboration.

  alias Muro.{Ast, Parser, Std, Subst}

  @shape "blaw accepts the buffer laws from agda/Muro/Buf.agda (bufLen/bufGet/bufSwap pair equations, len-set, get-set-same, get-set-other, get-idx-cong, get-oob, set-oob, and withBuf-elim)"
  @std_le "blaw expected the standard definition of Le"
  @le_key {__MODULE__, :std_le}

  @doc """
  `:ok` when `goal` is one buffer algebraic law and any `Le` in it is
  the standard `std:le.muro` definition. Otherwise `{:error, message}`.
  """
  def accept(book, goal) when is_list(book) do
    cond do
      buf_len_pair?(goal) -> :ok
      buf_get_pair?(goal) -> :ok
      buf_swap_eq?(goal) -> :ok
      len_set?(goal) -> :ok
      get_set_other?(goal) -> :ok
      get_idx_cong?(goal) -> :ok
      true -> accept_le_laws(book, goal)
    end
  end

  defp accept_le_laws(book, goal) do
    case le_law_match(goal) do
      :none ->
        {:error, @shape}

      {:needs_le, name} ->
        if name == "Le" and standard_le?(book) do
          :ok
        else
          {:error, @std_le}
        end
    end
  end

  defp le_law_match(goal) do
    cond do
      name = get_set_same_le(goal) -> {:needs_le, name}
      name = get_oob_le(goal) -> {:needs_le, name}
      name = set_oob_le(goal) -> {:needs_le, name}
      name = with_buf_elim_le(goal) -> {:needs_le, name}
      true -> :none
    end
  end

  # 1. {bufLen b ≡ (fst (bufLen b), b) : U64 × Buf E}
  defp buf_len_pair?(
         {:idt, {:prod, u64_ty, {:bufty, e}}, {:buflen, b},
          {:pair, {:letp, {:buflen, b2}, {:var, 1}}, b3}}
       ) do
    u64_ty?(u64_ty) and buf_elem?(e) and b == b2 and b == b3
  end

  defp buf_len_pair?(_), do: false

  # 2. {bufGet b i ≡ (fst (bufGet b i), b) : Opt E × Buf E}
  defp buf_get_pair?(
         {:idt, {:prod, opt_ty, {:bufty, e}}, {:bufget, b, i},
          {:pair, {:letp, {:bufget, b2, i2}, {:var, 1}}, b3}}
       ) do
    with {:ok, k} <- buf_elem_kind(e),
         {:ok, ^k} <- opt_elem_kind(opt_ty) do
      b == b2 and b == b3 and i == i2
    else
      _ -> false
    end
  end

  defp buf_get_pair?(_), do: false

  # 3. {bufSwap b i v ≡ (fst (bufGet b i), bufSet b i v) : Opt E × Buf E}
  defp buf_swap_eq?(
         {:idt, {:prod, opt_ty, {:bufty, e}}, {:bufswap, b, i, v},
          {:pair, {:letp, {:bufget, b2, i2}, {:var, 1}}, {:bufset, b3, i3, v3}}}
       ) do
    with {:ok, k} <- buf_elem_kind(e),
         {:ok, ^k} <- opt_elem_kind(opt_ty) do
      b == b2 and b == b3 and i == i2 and i == i3 and v == v3
    else
      _ -> false
    end
  end

  defp buf_swap_eq?(_), do: false

  # 4. {fst (bufLen (bufSet b i v)) ≡ fst (bufLen b) : U64}
  defp len_set?(
         {:idt, u64_ty, {:letp, {:buflen, {:bufset, b, _i, _v}}, {:var, 1}},
          {:letp, {:buflen, b2}, {:var, 1}}}
       ) do
    u64_ty?(u64_ty) and b == b2
  end

  defp len_set?(_), do: false

  # 5. Le (suc (toNat i)) (toNat (fst (bufLen b))) -> {fst (bufGet (bufSet b i v) i) ≡ wsome v : Opt E}
  defp get_set_same_le(
         {:pi, _q,
          {:app, {:app, {:def, le_name}, {:su, {:word, :ton, [i]}}},
           {:word, :ton, [{:letp, {:buflen, b}, {:var, 1}}]}}, _n,
          {:idt, opt_ty, {:letp, {:bufget, {:bufset, b1, i1, v}, i2}, {:var, 1}},
           {:word, :some, [v2]}}}
       ) do
    with {:ok, _k} <- opt_elem_kind(opt_ty),
         true <- b1 == Subst.wk(b),
         true <- i1 == Subst.wk(i),
         true <- i2 == i1,
         true <- v == v2 do
      le_name
    else
      _ -> nil
    end
  end

  defp get_set_same_le(_), do: nil

  # 6. ({toNat i ≡ toNat j : Nat} -> Empty) -> {fst (bufGet (bufSet b i v) j) ≡ fst (bufGet b j) : Opt E}
  defp get_set_other?(
         {:pi, _q, {:pi, _q2, {:idt, :nat, {:word, :ton, [i]}, {:word, :ton, [j]}}, _n2, :empty},
          _n,
          {:idt, opt_ty, {:letp, {:bufget, {:bufset, b1, i1, _v}, j1}, {:var, 1}},
           {:letp, {:bufget, b2, j2}, {:var, 1}}}}
       ) do
    with {:ok, _k} <- opt_elem_kind(opt_ty) do
      b1 == b2 and i1 == Subst.wk(i) and j1 == Subst.wk(j) and j2 == j1
    else
      _ -> false
    end
  end

  defp get_set_other?(_), do: false

  # 7. {toNat i ≡ toNat j : Nat} -> {fst (bufGet b i) ≡ fst (bufGet b j) : Opt E}
  defp get_idx_cong?(
         {:pi, _q, {:idt, :nat, {:word, :ton, [i]}, {:word, :ton, [j]}}, _n,
          {:idt, opt_ty, {:letp, {:bufget, b1, i1}, {:var, 1}},
           {:letp, {:bufget, b2, j1}, {:var, 1}}}}
       ) do
    with {:ok, _k} <- opt_elem_kind(opt_ty) do
      b1 == b2 and i1 == Subst.wk(i) and j1 == Subst.wk(j)
    else
      _ -> false
    end
  end

  defp get_idx_cong?(_), do: false

  # 8. Le (toNat (fst (bufLen b))) (toNat i) -> {fst (bufGet b i) ≡ wnone : Opt E}
  defp get_oob_le(
         {:pi, _q,
          {:app, {:app, {:def, le_name}, {:word, :ton, [{:letp, {:buflen, b}, {:var, 1}}]}},
           {:word, :ton, [i]}}, _n,
          {:idt, opt_ty, {:letp, {:bufget, b1, i1}, {:var, 1}}, {:word, :none, []}}}
       ) do
    with {:ok, _k} <- opt_elem_kind(opt_ty),
         true <- b1 == Subst.wk(b),
         true <- i1 == Subst.wk(i) do
      le_name
    else
      _ -> nil
    end
  end

  defp get_oob_le(_), do: nil

  # 9. Le (toNat (fst (bufLen b))) (toNat i) -> {bufSet b i v ≡ b : Buf E}
  defp set_oob_le(
         {:pi, _q,
          {:app, {:app, {:def, le_name}, {:word, :ton, [{:letp, {:buflen, b}, {:var, 1}}]}},
           {:word, :ton, [i]}}, _n, {:idt, {:bufty, e}, {:bufset, b1, i1, _v}, b2}}
       ) do
    with {:ok, _k} <- buf_elem_kind(e),
         true <- b1 == Subst.wk(b),
         true <- b2 == b1,
         true <- i1 == Subst.wk(i) do
      le_name
    else
      _ -> nil
    end
  end

  defp set_oob_le(_), do: nil

  # 10. withBuf-elim:
  #   Pi (-P : R -> Type) ->
  #   Pi (_ : Pi (-b : Buf E) ->
  #           Pi (_ : {fst (bufLen b) ≡ n : U64}) ->
  #           Pi (_ : Pi (+i : U64) ->
  #                   Pi (_ : Le (suc (toNat i)) (toNat n)) ->
  #                   {fst (bufGet b i) ≡ wsome init : Opt E}) ->
  #           P (f b)) ->
  #   P (withBuf E n init R f)
  defp with_buf_elim_le(
         {:pi, _qp, {:pi, _qr, r0, _nr, :typ}, _np,
          {:pi, _qk,
           {:pi, _qb, {:bufty, ek_ty}, _nb,
            {:pi, _qlen, {:idt, u64_len, {:letp, {:buflen, {:var, 0}}, {:var, 1}}, n_b}, _nlen,
             {:pi, _qget,
              {:pi, _qi, u64_i, _ni,
               {:pi, _qbnd,
                {:app, {:app, {:def, le_name}, {:su, {:word, :ton, [{:var, 0}]}}},
                 {:word, :ton, [n_i]}}, _nbnd,
                {:idt, opt_get, {:letp, {:bufget, {:var, 3}, {:var, 1}}, {:var, 1}},
                 {:word, :some, [init_i]}}}}, _nget, {:app, {:var, 3}, {:app, f_k, {:var, 2}}}}}},
           _nk, {:app, {:var, 1}, {:withbuf, e2, n2, init2, r2, f2}}}}
       ) do
    with {:ok, k} <- buf_elem_kind(ek_ty),
         {:ok, ^k} <- buf_elem_kind(e2),
         {:ok, ^k} <- opt_elem_kind(opt_get),
         true <- u64_ty?(u64_len),
         true <- u64_ty?(u64_i),
         {:ok, n0} <- unshift(n2, 2),
         {:ok, init0} <- unshift(init2, 2),
         {:ok, f0} <- unshift(f2, 2),
         true <- r2 == wk_n(r0, 2),
         true <- n_b == wk_n(n0, 2),
         true <- n_i == wk_n(n0, 4),
         true <- init_i == wk_n(init0, 5),
         true <- f_k == wk_n(f0, 4) do
      le_name
    else
      _ -> nil
    end
  end

  defp with_buf_elim_le(_), do: nil

  defp u64_ty?({:word, {:ty, :u64}, []}), do: true
  defp u64_ty?(_), do: false

  defp buf_elem?(e), do: match?({:ok, _}, buf_elem_kind(e))

  defp buf_elem_kind(:i64), do: {:ok, :i64}
  defp buf_elem_kind({:word, {:ty, k}, []}) when k in [:u8, :u32, :u64], do: {:ok, k}
  defp buf_elem_kind(_), do: :no

  defp opt_elem_kind({:word, {:optk, k}, []}) when k in [:u8, :u32, :u64, :i64], do: {:ok, k}
  defp opt_elem_kind({:word, :opt, [ty]}), do: buf_elem_kind(ty)
  defp opt_elem_kind(_), do: :no

  defp wk_n(t, 0), do: t
  defp wk_n(t, n) when n > 0, do: wk_n(Subst.wk(t), n - 1)

  # Lower every free de Bruijn variable >= d by d, refusing any free variable < d.
  defp unshift(term, d), do: unshift(term, 0, d)

  defp unshift({:var, x}, cutoff, d) do
    cond do
      x < cutoff -> {:ok, {:var, x}}
      x < cutoff + d -> :error
      true -> {:ok, {:var, x - d}}
    end
  end

  defp unshift({:pi, q, a, n, b}, c, d) do
    with {:ok, a1} <- unshift(a, c, d),
         {:ok, b1} <- unshift(b, c + 1, d) do
      {:ok, {:pi, q, a1, n, b1}}
    end
  end

  defp unshift({:lam, q, a, n, t}, c, d) do
    with {:ok, a1} <- unshift(a, c, d),
         {:ok, t1} <- unshift(t, c + 1, d) do
      {:ok, {:lam, q, a1, n, t1}}
    end
  end

  defp unshift({:letp, e, t}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, t1} <- unshift(t, c + 2, d) do
      {:ok, {:letp, e1, t1}}
    end
  end

  defp unshift({:nu, f}, c, d) do
    with {:ok, f1} <- unshift(f, c + 1, d), do: {:ok, {:nu, f1}}
  end

  defp unshift({:mnat, e, p, z, s}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, z1} <- unshift(z, c, d),
         {:ok, s1} <- unshift(s, c + 1, d) do
      {:ok, {:mnat, e1, p1, z1, s1}}
    end
  end

  defp unshift({:mdata, e, p, bs}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, bs1} <-
           unshift_list(bs, fn {name, ar, body} ->
             with {:ok, b1} <- unshift(body, c + ar, d), do: {:ok, {name, ar, b1}}
           end) do
      {:ok, {:mdata, e1, p1, bs1}}
    end
  end

  defp unshift({:mopt, e, p, bs}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, bs1} <-
           unshift_list(bs, fn {name, ar, body} ->
             with {:ok, b1} <- unshift(body, c + ar, d), do: {:ok, {name, ar, b1}}
           end) do
      {:ok, {:mopt, e1, p1, bs1}}
    end
  end

  defp unshift({tag, e, p, bs}, c, d) when tag in [:mwbool, :matom] do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, bs1} <-
           unshift_list(bs, fn {name, body} ->
             with {:ok, b1} <- unshift(body, c, d), do: {:ok, {name, b1}}
           end) do
      {:ok, {tag, e1, p1, bs1}}
    end
  end

  defp unshift({:memp, e, p}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d) do
      {:ok, {:memp, e1, p1}}
    end
  end

  defp unshift({:munit, e, p, u}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, u1} <- unshift(u, c, d) do
      {:ok, {:munit, e1, p1, u1}}
    end
  end

  defp unshift({:rwt, e, p, u}, c, d) do
    with {:ok, e1} <- unshift(e, c, d),
         {:ok, p1} <- unshift(p, c + 1, d),
         {:ok, u1} <- unshift(u, c, d) do
      {:ok, {:rwt, e1, p1, u1}}
    end
  end

  defp unshift({:pathp, n, ty, a, b}, c, d) do
    with {:ok, ty1} <- unshift(ty, c + 1, d),
         {:ok, a1} <- unshift(a, c, d),
         {:ok, b1} <- unshift(b, c, d) do
      {:ok, {:pathp, n, ty1, a1, b1}}
    end
  end

  defp unshift({:plam, n, t}, c, d) do
    with {:ok, t1} <- unshift(t, c + 1, d), do: {:ok, {:plam, n, t1}}
  end

  defp unshift({:coe, r, s, a, e}, c, d) do
    with {:ok, r1} <- unshift(r, c, d),
         {:ok, s1} <- unshift(s, c, d),
         {:ok, a1} <- unshift(a, c + 1, d),
         {:ok, e1} <- unshift(e, c, d) do
      {:ok, {:coe, r1, s1, a1, e1}}
    end
  end

  defp unshift({:word, op, args}, c, d) do
    with {:ok, args1} <- unshift_list(args, &unshift(&1, c, d)),
         do: {:ok, {:word, op, args1}}
  end

  defp unshift({:f32, op, args}, c, d) do
    with {:ok, args1} <- unshift_list(args, &unshift(&1, c, d)),
         do: {:ok, {:f32, op, args1}}
  end

  defp unshift({:def, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:nat, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:atom, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:slit, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:blit, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:buflit, _, _} = t, _c, _d), do: {:ok, t}
  defp unshift({:hole, _} = t, _c, _d), do: {:ok, t}

  defp unshift(t, c, d) when is_tuple(t) do
    [tag | elems] = Tuple.to_list(t)

    with {:ok, elems1} <- unshift_list(elems, &unshift(&1, c, d)) do
      {:ok, List.to_tuple([tag | elems1])}
    end
  end

  defp unshift(t, _c, _d), do: {:ok, t}

  defp unshift_list(list, fun) do
    Enum.reduce_while(list, {:ok, []}, fn x, {:ok, acc} ->
      case fun.(x) do
        {:ok, y} -> {:cont, {:ok, [y | acc]}}
        :error -> {:halt, :error}
      end
    end)
    |> case do
      {:ok, acc} -> {:ok, Enum.reverse(acc)}
      :error -> :error
    end
  end

  # Verify `Le` in `book` is the standard `std:le.muro` definition.
  defp standard_le?(book) do
    case Enum.find(book, fn
           %{name: "Le", mode: _, type: _, body: _} -> true
           _ -> false
         end) do
      %{mode: mode, type: ty, body: body} ->
        std = canonical_le()
        mode == std.mode and bare(ty) == std.type and bare(body) == std.body

      _ ->
        false
    end
  end

  defp canonical_le do
    case :persistent_term.get(@le_key, nil) do
      nil ->
        {:ok, source} = Std.source("le.muro")
        {:ok, book} = Parser.parse(source)
        decl = Enum.find(book, &(&1[:name] == "Le")) || raise "buf law: missing standard Le"
        {:ok, db} = Ast.def_to_db(decl)
        std = %{mode: db.mode, type: bare(db.type), body: bare(db.body)}
        :persistent_term.put(@le_key, std)
        std

      std ->
        std
    end
  end

  defp bare({:pi, q, a, _name, b}), do: {:pi, q, bare(a), bare(b)}
  defp bare({:lam, q, a, _name, t}), do: {:lam, q, bare(a), bare(t)}

  defp bare(term) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.map(&bare/1) |> List.to_tuple()
  end

  defp bare(terms) when is_list(terms), do: Enum.map(terms, &bare/1)
  defp bare(other), do: other
end
