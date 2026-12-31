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

  defp lift_n(rho, 0), do: rho
  defp lift_n(rho, n) when n > 0, do: lift_n(lift(rho), n - 1)

  def lifts_n(sigma, 0), do: sigma
  def lifts_n(sigma, n) when n > 0, do: lifts_n(lifts(sigma), n - 1)

  def ren(rho, t) do
    case t do
      {:var, i} ->
        {:var, rho.(i)}

      :typ ->
        :typ

      {:pi, q, a, x, b} ->
        {:pi, q, ren(rho, a), x, ren(lift(rho), b)}

      {:lam, q, a, x, u} ->
        {:lam, q, ren(rho, a), x, ren(lift(rho), u)}

      {:hole, loc} ->
        {:hole, loc}

      {:app, f, a} ->
        {:app, ren(rho, f), ren(rho, a)}

      :nat ->
        :nat

      :ze ->
        :ze

      {:nat, n} when is_integer(n) ->
        {:nat, n}

      {:su, u} ->
        {:su, ren(rho, u)}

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
        {:scat, ren(rho, a), ren(rho, b)}

      {:slen, a} ->
        {:slen, ren(rho, a)}

      {:seq, a, b} ->
        {:seq, ren(rho, a), ren(rho, b)}

      :bytes ->
        :bytes

      :slice ->
        :slice

      {:blit, bin} ->
        {:blit, bin}

      {:bcat, a, b} ->
        {:bcat, ren(rho, a), ren(rho, b)}

      {:blen, a} ->
        {:blen, ren(rho, a)}

      {:beq, a, b} ->
        {:beq, ren(rho, a), ren(rho, b)}

      {:xlen, a} ->
        {:xlen, ren(rho, a)}

      {:xeq, a, b} ->
        {:xeq, ren(rho, a), ren(rho, b)}

      {:bsub, a, b, c} ->
        {:bsub, ren(rho, a), ren(rho, b), ren(rho, c)}

      {:bget, a, b} ->
        {:bget, ren(rho, a), ren(rho, b)}

      {:aget, a, b} ->
        {:aget, ren(rho, a), ren(rho, b)}

      {:bunc, a} ->
        {:bunc, ren(rho, a)}

      {:bfold, ty, z, f, s} ->
        {:bfold, ren(rho, ty), ren(rho, z), ren(rho, f), ren(rho, s)}

      {:afold, ty, z, f, s} ->
        {:afold, ren(rho, ty), ren(rho, z), ren(rho, f), ren(rho, s)}

      {:sbytes, a} ->
        {:sbytes, ren(rho, a)}

      {:btil, a, b} ->
        {:btil, ren(rho, a), ren(rho, b)}

      {:baft, a, b} ->
        {:baft, ren(rho, a), ren(rho, b)}

      {:bufty, e} ->
        {:bufty, ren(rho, e)}

      {:buflit, k, vs} ->
        {:buflit, k, vs}

      {:withbuf, e, n, init, r, f} ->
        {:withbuf, ren(rho, e), ren(rho, n), ren(rho, init), ren(rho, r), ren(rho, f)}

      {:buflen, b} ->
        {:buflen, ren(rho, b)}

      {:bufget, b, i} ->
        {:bufget, ren(rho, b), ren(rho, i)}

      {:bufset, b, i, v} ->
        {:bufset, ren(rho, b), ren(rho, i), ren(rho, v)}

      {:bufswap, b, i, v} ->
        {:bufswap, ren(rho, b), ren(rho, i), ren(rho, v)}

      :blaw ->
        :blaw

      {:matom, e, p, bs} ->
        {:matom, ren(rho, e), ren(lift(rho), p), Enum.map(bs, fn {n, b} -> {n, ren(rho, b)} end)}

      {:mdata, e, p, bs} ->
        {:mdata, ren(rho, e), ren(lift(rho), p),
         Enum.map(bs, fn {n, ar, b} -> {n, ar, ren(lift_n(rho, ar), b)} end)}

      {tag, e, p, bs} when tag in [:mwbool, :mopt] ->
        {tag, ren(rho, e), ren(lift(rho), p),
         Enum.map(bs, fn {n, ar, b} -> {n, ar, ren(lift_n(rho, ar), b)} end)}

      {:mnat, e, p, z, s} ->
        {:mnat, ren(rho, e), ren(lift(rho), p), ren(rho, z), ren(lift(rho), s)}

      {:memp, e, p} ->
        {:memp, ren(rho, e), ren(lift(rho), p)}

      {:munit, e, p, u} ->
        {:munit, ren(rho, e), ren(lift(rho), p), ren(rho, u)}

      {:idt, a, x, y} ->
        {:idt, ren(rho, a), ren(rho, x), ren(rho, y)}

      :ivl ->
        :ivl

      :i0 ->
        :i0

      :i1 ->
        :i1

      {:pathp, x, a, a0, a1} ->
        {:pathp, x, ren(lift(rho), a), ren(rho, a0), ren(rho, a1)}

      {:plam, x, t} ->
        {:plam, x, ren(lift(rho), t)}

      {:papp, p, r} ->
        {:papp, ren(rho, p), ren(rho, r)}

      {:coe, r, s, i, a, e} ->
        {:coe, ren(rho, r), ren(rho, s), i, ren(lift(rho), a), ren(rho, e)}

      {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c} ->
        lr = lift(rho)

        {:hcom, ren(rho, r), ren(rho, s), j, ren(lr, a), ren(rho, x), k0, ren(lr, u0), k1,
         ren(lr, u1), jc, ren(lr, c)}

      {:trunc, a} ->
        {:trunc, ren(rho, a)}

      {:tinc, a} ->
        {:tinc, ren(rho, a)}

      {:tsquash, x, y, r} ->
        {:tsquash, ren(rho, x), ren(rho, y), ren(rho, r)}

      {:trec, a, b, h, f, e} ->
        {:trec, ren(rho, a), ren(rho, b), ren(rho, h), ren(rho, f), ren(rho, e)}

      {:quot, a, r} ->
        {:quot, ren(rho, a), ren(rho, r)}

      {:qcls, a} ->
        {:qcls, ren(rho, a)}

      {:qeq, a, b, rel, r} ->
        {:qeq, ren(rho, a), ren(rho, b), ren(rho, rel), ren(rho, r)}

      {:qsquash, p, q, r} ->
        {:qsquash, ren(rho, p), ren(rho, q), ren(rho, r)}

      {:qind, a, r, b, h, f, resp, e} ->
        {:qind, ren(rho, a), ren(rho, r), ren(rho, b), ren(rho, h), ren(rho, f), ren(rho, resp),
         ren(rho, e)}

      {:pdiscr, b, p} ->
        {:pdiscr, ren(rho, b), ren(rho, p)}

      :rfl ->
        :rfl

      {:rwt, e, p, u} ->
        {:rwt, ren(rho, e), ren(lift(rho), p), ren(rho, u)}

      {:def, n} ->
        {:def, n}

      {:ann, e, a} ->
        {:ann, ren(rho, e), ren(rho, a)}

      {:prod, a, b} ->
        {:prod, ren(rho, a), ren(rho, b)}

      {:pair, a, b} ->
        {:pair, ren(rho, a), ren(rho, b)}

      {:letp, e, t} ->
        {:letp, ren(rho, e), ren(lift(lift(rho)), t)}

      {:nu, f} ->
        {:nu, ren(lift(rho), f)}

      {:bisim, s, t} ->
        {:bisim, ren(rho, s), ren(rho, t)}

      {:unf, s, f} ->
        {:unf, ren(rho, s), ren(rho, f)}

      {:ucons, s} ->
        {:ucons, ren(rho, s)}

      :i64 ->
        :i64

      :f32ty ->
        :f32ty

      {:tensor, d, s} ->
        {:tensor, ren(rho, d), ren(rho, s)}

      {:addi, x, y} ->
        {:addi, ren(rho, x), ren(rho, y)}

      {:muli, x, y} ->
        {:muli, ren(rho, x), ren(rho, y)}

      {:addt, t, u} ->
        {:addt, ren(rho, t), ren(rho, u)}

      {:toi64, t} ->
        {:toi64, ren(rho, t)}

      {:packi, x, y} ->
        {:packi, ren(rho, x), ren(rho, y)}

      {:word, op, args} ->
        {:word, op, Enum.map(args, &ren(rho, &1))}

      {:f32, op, args} ->
        {:f32, op, Enum.map(args, &ren(rho, &1))}
    end
  end

  def wk(t), do: ren(fn i -> i + 1 end, t)

  def wk1(t), do: ren(lift(fn i -> i + 1 end), t)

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
    fill_dom = {:coe, wk(wk(s)), {:var, 0}, i_name, wk1(wk1(b)), {:var, 1}}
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
     {:hcom, wk(r), wk(s), "_", wk1(sub(lifts(inst_sigma(s)), b)), {:var, 0}, i_name,
      {:coe, {:var, 0}, wk(wk(s)), i_name, wk1(wk1(inst(b, :i0))), wk1(a0)}, i_name,
      {:coe, {:var, 0}, wk(wk(s)), i_name, wk1(wk1(inst(b, :i1))), wk1(a1)}, "_",
      {:coe, wk(wk(r)), wk(wk(s)), i_name, ren(coe_path_swap(), b), {:papp, wk(wk(p)), {:var, 0}}}}}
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
     {:pi, :affine, wk(b), "y", {:pathp, "_", wk(wk(wk(b))), {:var, 1}, {:var, 0}}}}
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
      {:pi, :affine, {:pathp, "_", wk(wk(wk(x))), {:var, 1}, {:var, 0}}, "p",
       {:pi, :affine, {:pathp, "_", wk(wk(wk(wk(x)))), {:var, 2}, {:var, 1}}, "q",
        {:pathp, "_", {:pathp, "_", wk(wk(wk(wk(wk(wk(x)))))), {:var, 4}, {:var, 3}},
         eta_path_tm({:var, 1}), eta_path_tm({:var, 0})}}}}}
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
      {:pi, :affine, {:app, {:app, wk(wk(r)), {:var, 1}}, {:var, 0}}, "rel",
       {:pathp, "i",
        {:app, wk(wk(wk(wk(b)))), {:qeq, {:var, 3}, {:var, 2}, {:var, 1}, {:var, 0}}},
        {:app, wk(wk(wk(f))), {:var, 2}}, {:app, wk(wk(wk(f))), {:var, 1}}}}}}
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

  def lifts(sigma) do
    fn
      0 -> {:var, 0}
      i -> wk(sigma.(i - 1))
    end
  end

  def sub(sigma, t) do
    case t do
      {:var, i} ->
        sigma.(i)

      :typ ->
        :typ

      {:pi, q, a, x, b} ->
        {:pi, q, sub(sigma, a), x, sub(lifts(sigma), b)}

      {:lam, q, a, x, u} ->
        {:lam, q, sub(sigma, a), x, sub(lifts(sigma), u)}

      {:hole, loc} ->
        {:hole, loc}

      {:app, f, a} ->
        {:app, sub(sigma, f), sub(sigma, a)}

      :nat ->
        :nat

      :ze ->
        :ze

      {:nat, n} when is_integer(n) ->
        {:nat, n}

      {:su, u} ->
        {:su, sub(sigma, u)}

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
        {:scat, sub(sigma, a), sub(sigma, b)}

      {:slen, a} ->
        {:slen, sub(sigma, a)}

      {:seq, a, b} ->
        {:seq, sub(sigma, a), sub(sigma, b)}

      :bytes ->
        :bytes

      :slice ->
        :slice

      {:blit, bin} ->
        {:blit, bin}

      {:bcat, a, b} ->
        {:bcat, sub(sigma, a), sub(sigma, b)}

      {:blen, a} ->
        {:blen, sub(sigma, a)}

      {:beq, a, b} ->
        {:beq, sub(sigma, a), sub(sigma, b)}

      {:xlen, a} ->
        {:xlen, sub(sigma, a)}

      {:xeq, a, b} ->
        {:xeq, sub(sigma, a), sub(sigma, b)}

      {:bsub, a, b, c} ->
        {:bsub, sub(sigma, a), sub(sigma, b), sub(sigma, c)}

      {:bget, a, b} ->
        {:bget, sub(sigma, a), sub(sigma, b)}

      {:aget, a, b} ->
        {:aget, sub(sigma, a), sub(sigma, b)}

      {:bunc, a} ->
        {:bunc, sub(sigma, a)}

      {:bfold, ty, z, f, s} ->
        {:bfold, sub(sigma, ty), sub(sigma, z), sub(sigma, f), sub(sigma, s)}

      {:afold, ty, z, f, s} ->
        {:afold, sub(sigma, ty), sub(sigma, z), sub(sigma, f), sub(sigma, s)}

      {:sbytes, a} ->
        {:sbytes, sub(sigma, a)}

      {:btil, a, b} ->
        {:btil, sub(sigma, a), sub(sigma, b)}

      {:baft, a, b} ->
        {:baft, sub(sigma, a), sub(sigma, b)}

      {:bufty, e} ->
        {:bufty, sub(sigma, e)}

      {:buflit, k, vs} ->
        {:buflit, k, vs}

      {:withbuf, e, n, init, r, f} ->
        {:withbuf, sub(sigma, e), sub(sigma, n), sub(sigma, init), sub(sigma, r), sub(sigma, f)}

      {:buflen, b} ->
        {:buflen, sub(sigma, b)}

      {:bufget, b, i} ->
        {:bufget, sub(sigma, b), sub(sigma, i)}

      {:bufset, b, i, v} ->
        {:bufset, sub(sigma, b), sub(sigma, i), sub(sigma, v)}

      {:bufswap, b, i, v} ->
        {:bufswap, sub(sigma, b), sub(sigma, i), sub(sigma, v)}

      :blaw ->
        :blaw

      {:matom, e, p, bs} ->
        {:matom, sub(sigma, e), sub(lifts(sigma), p),
         Enum.map(bs, fn {n, b} -> {n, sub(sigma, b)} end)}

      {:mdata, e, p, bs} ->
        {:mdata, sub(sigma, e), sub(lifts(sigma), p),
         Enum.map(bs, fn {n, ar, b} -> {n, ar, sub(lifts_n(sigma, ar), b)} end)}

      {tag, e, p, bs} when tag in [:mwbool, :mopt] ->
        {tag, sub(sigma, e), sub(lifts(sigma), p),
         Enum.map(bs, fn {n, ar, b} -> {n, ar, sub(lifts_n(sigma, ar), b)} end)}

      {:mnat, e, p, z, s} ->
        {:mnat, sub(sigma, e), sub(lifts(sigma), p), sub(sigma, z), sub(lifts(sigma), s)}

      {:memp, e, p} ->
        {:memp, sub(sigma, e), sub(lifts(sigma), p)}

      {:munit, e, p, u} ->
        {:munit, sub(sigma, e), sub(lifts(sigma), p), sub(sigma, u)}

      {:idt, a, x, y} ->
        {:idt, sub(sigma, a), sub(sigma, x), sub(sigma, y)}

      :ivl ->
        :ivl

      :i0 ->
        :i0

      :i1 ->
        :i1

      {:pathp, x, a, a0, a1} ->
        {:pathp, x, sub(lifts(sigma), a), sub(sigma, a0), sub(sigma, a1)}

      {:plam, x, t} ->
        {:plam, x, sub(lifts(sigma), t)}

      {:papp, p, r} ->
        {:papp, sub(sigma, p), sub(sigma, r)}

      {:coe, r, s, i, a, e} ->
        {:coe, sub(sigma, r), sub(sigma, s), i, sub(lifts(sigma), a), sub(sigma, e)}

      {:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c} ->
        ls = lifts(sigma)

        {:hcom, sub(sigma, r), sub(sigma, s), j, sub(ls, a), sub(sigma, x), k0, sub(ls, u0), k1,
         sub(ls, u1), jc, sub(ls, c)}

      {:trunc, a} ->
        {:trunc, sub(sigma, a)}

      {:tinc, a} ->
        {:tinc, sub(sigma, a)}

      {:tsquash, x, y, r} ->
        {:tsquash, sub(sigma, x), sub(sigma, y), sub(sigma, r)}

      {:trec, a, b, h, f, e} ->
        {:trec, sub(sigma, a), sub(sigma, b), sub(sigma, h), sub(sigma, f), sub(sigma, e)}

      {:quot, a, r} ->
        {:quot, sub(sigma, a), sub(sigma, r)}

      {:qcls, a} ->
        {:qcls, sub(sigma, a)}

      {:qeq, a, b, rel, r} ->
        {:qeq, sub(sigma, a), sub(sigma, b), sub(sigma, rel), sub(sigma, r)}

      {:qsquash, p, q, r} ->
        {:qsquash, sub(sigma, p), sub(sigma, q), sub(sigma, r)}

      {:qind, a, r, b, h, f, resp, e} ->
        {:qind, sub(sigma, a), sub(sigma, r), sub(sigma, b), sub(sigma, h), sub(sigma, f),
         sub(sigma, resp), sub(sigma, e)}

      {:pdiscr, b, p} ->
        {:pdiscr, sub(sigma, b), sub(sigma, p)}

      :rfl ->
        :rfl

      {:rwt, e, p, u} ->
        {:rwt, sub(sigma, e), sub(lifts(sigma), p), sub(sigma, u)}

      {:def, n} ->
        {:def, n}

      {:ann, e, a} ->
        {:ann, sub(sigma, e), sub(sigma, a)}

      {:prod, a, b} ->
        {:prod, sub(sigma, a), sub(sigma, b)}

      {:pair, a, b} ->
        {:pair, sub(sigma, a), sub(sigma, b)}

      {:letp, e, t} ->
        {:letp, sub(sigma, e), sub(lifts(lifts(sigma)), t)}

      {:nu, f} ->
        {:nu, sub(lifts(sigma), f)}

      {:bisim, s, t} ->
        {:bisim, sub(sigma, s), sub(sigma, t)}

      {:unf, s, f} ->
        {:unf, sub(sigma, s), sub(sigma, f)}

      {:ucons, s} ->
        {:ucons, sub(sigma, s)}

      :i64 ->
        :i64

      :f32ty ->
        :f32ty

      {:tensor, d, s} ->
        {:tensor, sub(sigma, d), sub(sigma, s)}

      {:addi, x, y} ->
        {:addi, sub(sigma, x), sub(sigma, y)}

      {:muli, x, y} ->
        {:muli, sub(sigma, x), sub(sigma, y)}

      {:addt, t, u} ->
        {:addt, sub(sigma, t), sub(sigma, u)}

      {:toi64, t} ->
        {:toi64, sub(sigma, t)}

      {:packi, x, y} ->
        {:packi, sub(sigma, x), sub(sigma, y)}

      {:word, op, args} ->
        {:word, op, Enum.map(args, &sub(sigma, &1))}

      {:f32, op, args} ->
        {:f32, op, Enum.map(args, &sub(sigma, &1))}
    end
  end

  def inst_sigma(u) do
    fn
      0 -> u
      i -> {:var, i - 1}
    end
  end

  def inst(t, u), do: sub(inst_sigma(u), t)

  def cons_sigma(e, tau) do
    fn
      0 -> e
      v -> tau.(v - 1)
    end
  end

  # Open two binders at once (Agda: inst₂): the inner one (0) gets b.
  def inst2(t, a, b), do: inst(inst(t, wk(b)), a)

  # Open n binders at once (Agda: appsFrom b args, β-reduced): the inner
  # binder (0) gets the last argument. The arguments live outside all n
  # binders, so they are substituted simultaneously. Opening them one at a
  # time with inst would need each argument weakened by the binders still
  # open over it, as inst2 does; without that, every field after the first
  # lands one variable too low.
  def inst_n(t, args) do
    n = length(args)
    rev = Enum.reverse(args)

    sub(
      fn
        i when i < n -> Enum.at(rev, i)
        i -> {:var, i - n}
      end,
      t
    )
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
      {:prod, {:app, wk(wk(p)), head({:var, 0})}, {:app, {:var, 1}, tail({:var, 0})}}

    fam = {:lam, :affine, wk(stream(a)), "s", body}
    {:app, {:nu, fam}, s}
  end

  @doc """
  `σ ~ τ` unfolds to `{head σ ≡ head τ} × (tail σ ~ tail τ)`.
  """
  def bisim(a, s, t) do
    st = stream(a)

    inner =
      {:lam, :affine, wk(wk(st)), "t",
       {:prod, {:idt, wk(wk(wk(a))), head({:var, 1}), head({:var, 0})},
        {:app, {:app, {:var, 2}, tail({:var, 1})}, tail({:var, 0})}}}

    fam = {:lam, :affine, wk(st), "s", inner}
    {:app, {:app, {:nu, fam}, s}, t}
  end
end
