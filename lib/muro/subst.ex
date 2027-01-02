defmodule Muro.Subst do
  @moduledoc """
  Rename / substitute / instantiate de Bruijn terms. Mirrors Muro.Subst.
  """

  def lift(rho) do
    fn
      0 -> 0
      i -> rho.(i - 1) + 1
    end
  end

  def lifts(sigma) do
    fn
      0 -> {:var, 0}
      i -> wk(sigma.(i - 1))
    end
  end

  def lifts_n(sigma, 0), do: sigma

  def lifts_n(sigma, n) when is_integer(n) and n > 0 do
    fn
      i when i < n -> {:var, i}
      i -> wk_n(sigma.(i - n), n)
    end
  end

  def ren(rho, t) when is_function(rho, 1), do: walk({:ren, rho}, 0, t)

  def sub(sigma, t) when is_function(sigma, 1), do: walk(sigma, 0, t)

  def wk(t), do: walk({:shift, 1}, 0, t)

  def wk1(t), do: walk({:shift, 1}, 1, t)

  defp wk_n(t, 0), do: t
  defp wk_n(t, n) when is_integer(n) and n > 0, do: shift_if(t, n)

  defp shift_if(t, 0), do: t
  defp shift_if(t, _d) when is_atom(t), do: t
  defp shift_if({:nat, _} = t, _d), do: t
  defp shift_if({:atom, _} = t, _d), do: t
  defp shift_if({:slit, _} = t, _d), do: t
  defp shift_if({:blit, _} = t, _d), do: t
  defp shift_if({:buflit, _, _} = t, _d), do: t
  defp shift_if({:def, _} = t, _d), do: t
  defp shift_if({:hole, _} = t, _d), do: t
  defp shift_if({:word, _, []} = t, _d), do: t
  defp shift_if({:f32, _, []} = t, _d), do: t
  defp shift_if(t, d), do: walk({:shift, d}, 0, t)

  # Single depth-indexed traversal shared by renaming, shifting, and
  # substitution. Tracking binder depth `d` avoids nested `lift`/`lifts`
  # closures and repeated `wk` passes over substituted terms:
  #   - variables bound inside the traversal (`i < d`) stay `{:var, i}` in O(1);
  #   - substituted terms are weakened once by `d` instead of `d` times by 1.
  defp walk(op, d, t) do
    case t do
      {:var, i} ->
        if i < d, do: {:var, i}, else: apply_var(op, d, i)

      :typ ->
        :typ

      {:pi, q, a, x, b} ->
        {:pi, q, walk(op, d, a), x, walk(op, d + 1, b)}

      {:lam, q, a, x, u} ->
        {:lam, q, walk(op, d, a), x, walk(op, d + 1, u)}

      {:hole, loc} ->
        {:hole, loc}

      {:app, f, a} ->
        {:app, walk(op, d, f), walk(op, d, a)}

      :nat ->
        :nat

      :ze ->
        :ze

      {:nat, n} when is_integer(n) ->
        {:nat, n}

      {:su, u} ->
        {:su, walk(op, d, u)}

      :unit ->
        :unit

      :one ->
        :one

      :empty ->
        :empty

      :atom ->
        :atom

      {:atom, n} ->
        {:atom, n}

      :string ->
        :string

      {:slit, bin} ->
        {:slit, bin}

      {:scat, a, b} ->
        {:scat, walk(op, d, a), walk(op, d, b)}

      {:slen, a} ->
        {:slen, walk(op, d, a)}

      {:seq, a, b} ->
        {:seq, walk(op, d, a), walk(op, d, b)}

      :bytes ->
        :bytes

      :slice ->
        :slice

      {:blit, bin} ->
        {:blit, bin}

      {:bcat, a, b} ->
        {:bcat, walk(op, d, a), walk(op, d, b)}

      {:blen, a} ->
        {:blen, walk(op, d, a)}

      {:beq, a, b} ->
        {:beq, walk(op, d, a), walk(op, d, b)}

      {:xlen, a} ->
        {:xlen, walk(op, d, a)}

      {:xeq, a, b} ->
        {:xeq, walk(op, d, a), walk(op, d, b)}

      {:bsub, a, b, c} ->
        {:bsub, walk(op, d, a), walk(op, d, b), walk(op, d, c)}

      {:bget, a, b} ->
        {:bget, walk(op, d, a), walk(op, d, b)}

      {:aget, a, b} ->
        {:aget, walk(op, d, a), walk(op, d, b)}

      {:bunc, a} ->
        {:bunc, walk(op, d, a)}

      {:bfold, ty, z, f, s} ->
        {:bfold, walk(op, d, ty), walk(op, d, z), walk(op, d, f), walk(op, d, s)}

      {:afold, ty, z, f, s} ->
        {:afold, walk(op, d, ty), walk(op, d, z), walk(op, d, f), walk(op, d, s)}

      {:sbytes, a} ->
        {:sbytes, walk(op, d, a)}

      {:btil, a, b} ->
        {:btil, walk(op, d, a), walk(op, d, b)}

      {:baft, a, b} ->
        {:baft, walk(op, d, a), walk(op, d, b)}

      {:bufty, e} ->
        {:bufty, walk(op, d, e)}

      {:buflit, k, vs} ->
        {:buflit, k, vs}

      {:withbuf, e, n, init, r, f} ->
        {:withbuf, walk(op, d, e), walk(op, d, n), walk(op, d, init), walk(op, d, r),
         walk(op, d, f)}

      {:buflen, b} ->
        {:buflen, walk(op, d, b)}

      {:bufget, b, i} ->
        {:bufget, walk(op, d, b), walk(op, d, i)}

      {:bufset, b, i, v} ->
        {:bufset, walk(op, d, b), walk(op, d, i), walk(op, d, v)}

      {:bufswap, b, i, v} ->
        {:bufswap, walk(op, d, b), walk(op, d, i), walk(op, d, v)}

      {:matom, e, p, bs} ->
        {:matom, walk(op, d, e), walk(op, d + 1, p), walk_atom_branches(op, d, bs)}

      {:mdata, e, p, bs} ->
        {:mdata, walk(op, d, e), walk(op, d + 1, p), walk_data_branches(op, d, bs)}

      {tag, e, p, bs} when tag in [:mwbool, :mopt] ->
        {tag, walk(op, d, e), walk(op, d + 1, p), walk_data_branches(op, d, bs)}

      {:mnat, e, p, z, s} ->
        {:mnat, walk(op, d, e), walk(op, d + 1, p), walk(op, d, z), walk(op, d + 1, s)}

      {:memp, e, p} ->
        {:memp, walk(op, d, e), walk(op, d + 1, p)}

      {:munit, e, p, u} ->
        {:munit, walk(op, d, e), walk(op, d + 1, p), walk(op, d, u)}

      {:idt, a, x, y} ->
        {:idt, walk(op, d, a), walk(op, d, x), walk(op, d, y)}

      :ivl ->
        :ivl

      :i0 ->
        :i0

      :i1 ->
        :i1

      {:pathp, x, a, a0, a1} ->
        {:pathp, x, walk(op, d + 1, a), walk(op, d, a0), walk(op, d, a1)}

      {:plam, x, body} ->
        {:plam, x, walk(op, d + 1, body)}

      {:papp, p, r} ->
        {:papp, walk(op, d, p), walk(op, d, r)}

      {:coe, r, s, i, a, e} ->
        {:coe, walk(op, d, r), walk(op, d, s), i, walk(op, d + 1, a), walk(op, d, e)}

      {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c} ->
        d1 = d + 1

        {:hcom, walk(op, d, r), walk(op, d, s), j, walk(op, d1, a), walk(op, d, x), k0,
         walk(op, d1, u0), k1, walk(op, d1, u1), jc, walk(op, d1, c)}

      {:trunc, a} ->
        {:trunc, walk(op, d, a)}

      {:tinc, a} ->
        {:tinc, walk(op, d, a)}

      {:tsquash, x, y, r} ->
        {:tsquash, walk(op, d, x), walk(op, d, y), walk(op, d, r)}

      {:trec, a, b, h, f, e} ->
        {:trec, walk(op, d, a), walk(op, d, b), walk(op, d, h), walk(op, d, f), walk(op, d, e)}

      {:quot, a, r} ->
        {:quot, walk(op, d, a), walk(op, d, r)}

      {:qcls, a} ->
        {:qcls, walk(op, d, a)}

      {:qeq, a, b, rel, r} ->
        {:qeq, walk(op, d, a), walk(op, d, b), walk(op, d, rel), walk(op, d, r)}

      {:qsquash, p, q, r} ->
        {:qsquash, walk(op, d, p), walk(op, d, q), walk(op, d, r)}

      {:qind, a, r, b, h, f, resp, e} ->
        {:qind, walk(op, d, a), walk(op, d, r), walk(op, d, b), walk(op, d, h), walk(op, d, f),
         walk(op, d, resp), walk(op, d, e)}

      {:pdiscr, b, p} ->
        {:pdiscr, walk(op, d, b), walk(op, d, p)}

      :rfl ->
        :rfl

      {:rwt, e, p, u} ->
        {:rwt, walk(op, d, e), walk(op, d + 1, p), walk(op, d, u)}

      {:def, n} ->
        {:def, n}

      {:ann, e, a} ->
        {:ann, walk(op, d, e), walk(op, d, a)}

      {:prod, a, b} ->
        {:prod, walk(op, d, a), walk(op, d, b)}

      {:pair, a, b} ->
        {:pair, walk(op, d, a), walk(op, d, b)}

      {:letp, e, body} ->
        {:letp, walk(op, d, e), walk(op, d + 2, body)}

      {:nu, f} ->
        {:nu, walk(op, d + 1, f)}

      {:bisim, s, t} ->
        {:bisim, walk(op, d, s), walk(op, d, t)}

      {:unf, s, f} ->
        {:unf, walk(op, d, s), walk(op, d, f)}

      {:ucons, s} ->
        {:ucons, walk(op, d, s)}

      :i64 ->
        :i64

      :f32ty ->
        :f32ty

      {:tensor, dim, s} ->
        {:tensor, walk(op, d, dim), walk(op, d, s)}

      {:addi, x, y} ->
        {:addi, walk(op, d, x), walk(op, d, y)}

      {:muli, x, y} ->
        {:muli, walk(op, d, x), walk(op, d, y)}

      {:addt, t1, u} ->
        {:addt, walk(op, d, t1), walk(op, d, u)}

      {:toi64, t1} ->
        {:toi64, walk(op, d, t1)}

      {:packi, x, y} ->
        {:packi, walk(op, d, x), walk(op, d, y)}

      {:word, wop, []} ->
        {:word, wop, []}

      {:word, wop, [a]} ->
        {:word, wop, [walk(op, d, a)]}

      {:word, wop, [a, b]} ->
        {:word, wop, [walk(op, d, a), walk(op, d, b)]}

      {:word, wop, args} ->
        {:word, wop, walk_list(op, d, args)}

      {:f32, fop, []} ->
        {:f32, fop, []}

      {:f32, fop, [a]} ->
        {:f32, fop, [walk(op, d, a)]}

      {:f32, fop, [a, b]} ->
        {:f32, fop, [walk(op, d, a), walk(op, d, b)]}

      {:f32, fop, args} ->
        {:f32, fop, walk_list(op, d, args)}
    end
  end

  defp apply_var({:shift, delta}, _d, i), do: {:var, i + delta}

  defp apply_var({:inst, u}, d, i) do
    if i == d, do: shift_if(u, d), else: {:var, i - 1}
  end

  defp apply_var({:inst2, a, b}, d, i) do
    cond do
      i == d -> shift_if(b, d)
      i == d + 1 -> shift_if(a, d)
      true -> {:var, i - 2}
    end
  end

  defp apply_var({:inst_n, n, tup}, d, i) do
    if i < d + n do
      shift_if(elem(tup, i - d), d)
    else
      {:var, i - n}
    end
  end

  defp apply_var({:ren, rho}, d, i), do: {:var, rho.(i - d) + d}

  defp apply_var(sigma, d, i), do: shift_if(sigma.(i - d), d)

  defp walk_list(_op, _d, []), do: []
  defp walk_list(op, d, [h | t]), do: [walk(op, d, h) | walk_list(op, d, t)]

  defp walk_atom_branches(_op, _d, []), do: []

  defp walk_atom_branches(op, d, [{n, b} | rest]),
    do: [{n, walk(op, d, b)} | walk_atom_branches(op, d, rest)]

  defp walk_data_branches(_op, _d, []), do: []

  defp walk_data_branches(op, d, [{n, ar, b} | rest]),
    do: [{n, ar, walk(op, d + ar, b)} | walk_data_branches(op, d, rest)]

  def fst_tm(e), do: {:letp, e, {:var, 1}}
  def snd_tm(e), do: {:letp, e, {:var, 0}}

  defp coe_dom_sigma(xi) do
    fn
      0 -> xi
      1 -> {:var, 0}
      v -> {:var, v}
    end
  end

  def coe_pi(r, s, i_name, q, b, x_name, c, f) do
    fill_dom = {:coe, wk_n(s, 2), {:var, 0}, i_name, walk({:shift, 2}, 1, b), {:var, 1}}
    cod = sub(coe_dom_sigma(fill_dom), c)
    arg = {:coe, wk(s), wk(r), i_name, wk1(b), {:var, 0}}
    {:lam, q, inst(b, s), x_name, {:coe, wk(r), wk(s), i_name, cod, {:app, wk(f), arg}}}
  end

  defp coe_path_swap do
    fn
      0 -> 1
      1 -> 0
      v -> v + 1
    end
  end

  def coe_pathp(r, s, i_name, j_name, b, a0, a1, p) do
    {:plam, j_name,
     {:hcom, wk(r), wk(s), "_", wk1(walk({:inst, s}, 1, b)), {:var, 0}, i_name,
      {:coe, {:var, 0}, wk_n(s, 2), i_name, walk({:shift, 2}, 1, inst(b, :i0)), wk1(a0)}, i_name,
      {:coe, {:var, 0}, wk_n(s, 2), i_name, walk({:shift, 2}, 1, inst(b, :i1)), wk1(a1)}, "_",
      {:coe, wk_n(r, 2), wk_n(s, 2), i_name, ren(coe_path_swap(), b),
       {:papp, wk_n(p, 2), {:var, 0}}}}}
  end

  def trunc_prop_tm(t) do
    {:lam, :affine, {:trunc, t}, "u",
     {:lam, :affine, wk({:trunc, t}), "v",
      {:plam, "i", {:tsquash, {:var, 2}, {:var, 1}, {:var, 0}}}}}
  end

  def coe_trunc(r, s, i_name, b, e) do
    br = inst(b, r)
    bs = inst(b, s)

    {:trec, br, {:trunc, bs}, trunc_prop_tm(bs),
     {:lam, :affine, br, "x", {:tinc, {:coe, wk(r), wk(s), i_name, wk1(b), {:var, 0}}}}, e}
  end

  def is_prop_ty(b) do
    {:pi, :affine, b, "x",
     {:pi, :affine, wk(b), "y", {:pathp, "_", wk_n(b, 3), {:var, 1}, {:var, 0}}}}
  end

  def quot_rel_kind(a) do
    {:pi, :affine, a, "x", {:pi, :affine, wk(a), "y", :typ}}
  end

  def qind_mot_kind(a, r) do
    {:pi, :affine, {:quot, a, r}, "z", :typ}
  end

  def eta_path_tm(p) do
    {:plam, "i", {:papp, wk(p), {:var, 0}}}
  end

  def is_set_ty(x) do
    {:pi, :affine, x, "x",
     {:pi, :affine, wk(x), "y",
      {:pi, :affine, {:pathp, "_", wk_n(x, 3), {:var, 1}, {:var, 0}}, "p",
       {:pi, :affine, {:pathp, "_", wk_n(x, 4), {:var, 2}, {:var, 1}}, "q",
        {:pathp, "_", {:pathp, "_", wk_n(x, 6), {:var, 4}, {:var, 3}}, eta_path_tm({:var, 1}),
         eta_path_tm({:var, 0})}}}}}
  end

  def qind_set_ty(a, r, b) do
    {:pi, :affine, {:quot, a, r}, "z", is_set_ty({:app, wk(b), {:var, 0}})}
  end

  def qind_cls_ty(a, b) do
    {:pi, :affine, a, "x", {:app, wk(b), {:qcls, {:var, 0}}}}
  end

  def qind_resp_ty(a, r, b, f) do
    {:pi, :affine, a, "x",
     {:pi, :affine, wk(a), "y",
      {:pi, :affine, {:app, {:app, wk_n(r, 2), {:var, 1}}, {:var, 0}}, "rel",
       {:pathp, "i", {:app, wk_n(b, 4), {:qeq, {:var, 3}, {:var, 2}, {:var, 1}, {:var, 0}}},
        {:app, wk_n(f, 3), {:var, 2}}, {:app, wk_n(f, 3), {:var, 1}}}}}}
  end

  # Undo a single weakening (Agda: strengthen = renM unwk).
  def strengthen(t) do
    {:ok,
     ren(
       fn
         0 -> throw({__MODULE__, :bound1})
         i -> i - 1
       end,
       t
     )}
  catch
    {__MODULE__, :bound1} ->
      {:error, "not a weakening"}
  end

  # Undo a double weakening (Agda: strengthen₂ = renM unwk₂). The renaming
  # refuses the two nearest variables; ren carries the refusal out.
  def strengthen2(t) do
    {:ok,
     ren(
       fn
         i when i < 2 -> throw({__MODULE__, :bound})
         i -> i - 2
       end,
       t
     )}
  catch
    {__MODULE__, :bound} ->
      {:error, "let: the body's type mentions a component of the pair"}
  end

  def closed(t), do: t

  def inst_sigma(u) do
    fn
      0 -> u
      i -> {:var, i - 1}
    end
  end

  def inst(t, u), do: walk({:inst, u}, 0, t)

  def cons_sigma(e, tau) do
    fn
      0 -> e
      v -> tau.(v - 1)
    end
  end

  # Open two binders at once (Agda: inst₂): the inner one (0) gets b.
  def inst2(t, a, b), do: walk({:inst2, a, b}, 0, t)

  # Open n binders at once (Agda: appsFrom b args, β-reduced): the inner
  # binder (0) gets the last argument. The arguments live outside all n
  # binders, so they are substituted simultaneously. Opening them one at a
  # time with inst would need each argument weakened by the binders still
  # open over it, as inst2 does; without that, every field after the first
  # lands one variable too low.
  def inst_n(t, []), do: t
  def inst_n(t, [a]), do: walk({:inst, a}, 0, t)
  def inst_n(t, [a, b]), do: walk({:inst2, a, b}, 0, t)

  def inst_n(t, args) do
    tup = args |> Enum.reverse() |> List.to_tuple()
    walk({:inst_n, tuple_size(tup), tup}, 0, t)
  end

  def apps_from(f, args), do: Enum.reduce(args, f, fn a, acc -> {:app, acc, a} end)

  def mot_suc(p) do
    sub(
      fn
        0 -> {:su, {:var, 0}}
        i -> {:var, i}
      end,
      p
    )
  end

  # The wsome arm opens one binder. Index 0 of the motive becomes
  # wsome of that binder. Outer indices stay put, as in mot_suc.
  def mot_some(p) do
    sub(
      fn
        0 -> {:word, :some, [{:var, 0}]}
        i -> {:var, i}
      end,
      p
    )
  end

  @doc """
  `Stream A = ν X. A × X`.
  """
  def stream(a), do: {:nu, {:prod, wk(a), {:var, 0}}}

  # fst t = let (a, _) = t in a. snd t = let (_, b) = t in b.
  def head(t), do: {:letp, {:ucons, t}, {:var, 1}}
  def tail(t), do: {:letp, {:ucons, t}, {:var, 0}}

  @doc """
  `Always P s` unfolds to `P (head s) × Always P (tail s)`.
  The binder is a predicate at a stream.
  """
  def always(a, p, s) do
    body =
      {:prod, {:app, wk_n(p, 2), head({:var, 0})}, {:app, {:var, 1}, tail({:var, 0})}}

    fam = {:lam, :affine, wk(stream(a)), "s", body}
    {:app, {:nu, fam}, s}
  end

  @doc """
  `σ ~ τ` unfolds to `{head σ ≡ head τ} × (tail σ ~ tail τ)`.
  """
  def bisim(a, s, t) do
    st = stream(a)

    inner =
      {:lam, :affine, wk_n(st, 2), "t",
       {:prod, {:idt, wk_n(a, 3), head({:var, 1}), head({:var, 0})},
        {:app, {:app, {:var, 2}, tail({:var, 1})}, tail({:var, 0})}}}

    fam = {:lam, :affine, wk(st), "s", inner}
    {:app, {:app, {:nu, fam}, s}, t}
  end
end
