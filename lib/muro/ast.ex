defmodule Muro.Ast do
  @moduledoc """
  Named FOAS (parser / pretty / emit) and de Bruijn terms (checker).
  """

  # `:linear` is Mark m1 in agda/Muro/Arrow.agda: the affine quantity,
  # plus a must-use obligation. It is not a fourth Agda Qty.
  # `{:grade, c, t}` is the pair in agda/Muro/Grade.agda. It is not a Qty.
  @type grade :: non_neg_integer() | :w | {:iv, non_neg_integer() | :w, non_neg_integer() | :w}
  @type qty :: :affine | :reuse | :erased | :linear | {:grade, grade, grade}
  @type mode :: :run | :spec | :evidence
  @type name :: String.t()

  # Named FOAS. Binders carry the name string.
  @type named ::
          {:var, name}
          | :typ
          | {:pi, qty, named, name, named}
          | {:lam, qty, named, name, named}
          | {:app, named, named}
          | :nat
          | :ze
          | {:nat, non_neg_integer()}
          | {:su, named}
          | :unit
          | :one
          | :empty
          | {:mdata, named, name, named, [{name, [name], named}]}
          | {:mwbool, named, name, named, [{name, [name], named}]}
          | {:mopt, named, name, named, [{name, [name], named}]}
          | {:mnat, named, name, named, named, name, named}
          | {:memp, named, name, named}
          | {:munit, named, name, named, named}
          | {:idt, named, named, named}
          | :rfl
          | {:rwt, named, name, named, named}
          | :ivl
          | :i0
          | :i1
          | {:pathp, name, named, named, named}
          | {:plam, name, named}
          | {:papp, named, named}
          | {:coe, named, named, name, named, named}
          | {:hcom, named, named, name, named, named, name, named, name, named, name, named}
          | {:trunc, named}
          | {:tinc, named}
          | {:tsquash, named, named, named}
          | {:trec, named, named, named, named, named}
          | {:quot, named, named}
          | {:qcls, named}
          | {:qeq, named, named, named, named}
          | {:qsquash, named, named, named}
          | {:qind, named, named, named, named, named, named, named}
          | {:pdiscr, named, named}
          | {:def, name}
          | {:ann, named, named}
          | {:prod, named, named}
          | {:pair, named, named}
          | {:letp, named, name, name, named}
          | {:stream, named}
          | {:always, named, named, named}
          | {:bisim, named, named}
          | {:nu, name, named}
          | {:unf, named, named}
          | {:ucons, named}
          | :atom
          | {:atom, name}
          | {:matom, named, name, named, [{name, named}]}
          | :string
          | {:slit, binary()}
          | {:scat, named, named}
          | {:slen, named}
          | {:seq, named, named}
          | :bytes
          | :slice
          | {:blit, binary()}
          | {:bcat, named, named}
          | {:blen, named}
          | {:beq, named, named}
          | {:xlen, named}
          | {:xeq, named, named}
          | {:bsub, named, named, named}
          | {:bget, named, named}
          | {:aget, named, named}
          | {:bunc, named}
          | {:bfold, named, named, named, named}
          | {:afold, named, named, named, named}
          | {:sbytes, named}
          | {:btil, named, named}
          | {:baft, named, named}
          | {:bufty, named}
          | {:withbuf, named, named, named, named, named}
          | {:buflen, named}
          | {:bufget, named, named}
          | {:bufset, named, named, named}
          | {:bufswap, named, named, named}
          | :i64
          | :f32ty
          | {:tensor, named, named}
          | {:addi, named, named}
          | {:muli, named, named}
          | {:addt, named, named}
          | {:toi64, named}
          | {:packi, named, named}
          | {:word, word_op(), [named]}
          | {:f32, f32_op(), [named]}
          | {:hole, {pos_integer(), pos_integer()} | nil}

  # de Bruijn. Indices count from the nearest binder (0). Binder
  # names on Π / λ are for errors only; lookup is still by index.
  @type db ::
          {:var, non_neg_integer()}
          | :typ
          | {:pi, qty, db, name, db}
          | {:lam, qty, db, name, db}
          | {:app, db, db}
          | :nat
          | :ze
          | {:nat, non_neg_integer()}
          | {:su, db}
          | :unit
          | :one
          | :empty
          | {:mdata, db, db, [{name, non_neg_integer(), db}]}
          | {:mwbool, db, db, [{name, non_neg_integer(), db}]}
          | {:mopt, db, db, [{name, non_neg_integer(), db}]}
          | {:mnat, db, db, db, db}
          | {:memp, db, db}
          | {:munit, db, db, db}
          | {:idt, db, db, db}
          | :rfl
          | {:rwt, db, db, db}
          | :ivl
          | :i0
          | :i1
          | {:pathp, name, db, db, db}
          | {:plam, name, db}
          | {:papp, db, db}
          | {:coe, db, db, name, db, db}
          | {:hcom, db, db, name, db, db, name, db, name, db, name, db}
          | {:trunc, db}
          | {:tinc, db}
          | {:tsquash, db, db, db}
          | {:trec, db, db, db, db, db}
          | {:quot, db, db}
          | {:qcls, db}
          | {:qeq, db, db, db, db}
          | {:qsquash, db, db, db}
          | {:qind, db, db, db, db, db, db, db}
          | {:pdiscr, db, db}
          | {:def, name}
          | {:ann, db, db}
          | {:prod, db, db}
          | {:pair, db, db}
          | {:letp, db, db}
          | {:nu, db}
          | {:bisim, db, db}
          | {:unf, db, db}
          | {:ucons, db}
          | :atom
          | {:atom, name}
          | {:matom, db, db, [{name, db}]}
          | :string
          | {:slit, binary()}
          | {:scat, db, db}
          | {:slen, db}
          | {:seq, db, db}
          | :bytes
          | :slice
          | {:blit, binary()}
          | {:bcat, db, db}
          | {:blen, db}
          | {:beq, db, db}
          | {:xlen, db}
          | {:xeq, db, db}
          | {:bsub, db, db, db}
          | {:bget, db, db}
          | {:aget, db, db}
          | {:bunc, db}
          | {:bfold, db, db, db, db}
          | {:afold, db, db, db, db}
          | {:sbytes, db}
          | {:btil, db, db}
          | {:baft, db, db}
          | {:bufty, db}
          | {:buflit, word_kind(), tuple()}
          | {:withbuf, db, db, db, db, db}
          | {:buflen, db}
          | {:bufget, db, db}
          | {:bufset, db, db, db}
          | {:bufswap, db, db, db}
          | :i64
          | :f32ty
          | {:tensor, db, db}
          | {:addi, db, db}
          | {:muli, db, db}
          | {:addt, db, db}
          | {:toi64, db}
          | {:packi, db, db}
          | {:word, word_op(), [db]}
          | {:f32, f32_op(), [db]}
          | {:hole, {pos_integer(), pos_integer()} | nil}

  @type word_kind :: :u8 | :u32 | :u64 | :i64

  @type word_op ::
          {:ty, :u8 | :u32 | :u64}
          | {:lit, word_kind(), non_neg_integer()}
          | {:of, word_kind()}
          | :ton
          | :add
          | :sub
          | :mul
          | :cadd
          | :csub
          | :cmul
          | :div
          | :rem
          | :eq
          | :lt
          | :le
          | :and
          | :or
          | :xor
          | :not
          | :shl
          | :shr
          | {:cast, word_kind()}
          | :bool
          | true
          | false
          | :opt
          | {:optk, word_kind()}
          | :some
          | :none
          | :link
          | :law

  @type f32_op ::
          {:flit, non_neg_integer()}
          | :fneg
          | :frsqrt
          | :fadd
          | :fsub
          | :fmul
          | :fdiv
          | :fmin
          | :fmax
          | :flt
          | :fle

  @type defn :: %{
          name: name,
          mode: mode,
          type: named,
          body: named
        }

  @type book :: [defn]

  @doc """
  Immediate subterms of a named term, in the order the parser records
  source spans. Binder names are not terms. A leaf has none.
  """
  def children(t) do
    case t do
      {:su, a} -> [a]
      {:stream, a} -> [a]
      {:always, a, p, s} -> [a, p, s]
      {:bisim, a, b} -> [a, b]
      {:unf, a, b} -> [a, b]
      {:ucons, a} -> [a]
      {:pi, _, a, _, b} -> [a, b]
      {:lam, _, a, _, b} -> [a, b]
      {:app, a, b} -> [a, b]
      {:prod, a, b} -> [a, b]
      {:pair, a, b} -> [a, b]
      {:letp, e, _, _, b} -> [e, b]
      {:idt, ty, a, b} -> [ty, a, b]
      {:rwt, e, _, p, b} -> [e, p, b]
      {:pathp, _, ty, a, b} -> [ty, a, b]
      {:plam, _, t} -> [t]
      {:papp, p, r} -> [p, r]
      {:coe, r, s, _, a, e} -> [r, s, a, e]
      {:hcom, r, s, _, a, x, _, u0, _, u1, _, c} -> [r, s, a, x, u0, u1, c]
      {:trunc, a} -> [a]
      {:tinc, a} -> [a]
      {:tsquash, x, y, r} -> [x, y, r]
      {:trec, a, b, h, f, e} -> [a, b, h, f, e]
      {:quot, a, r} -> [a, r]
      {:qcls, a} -> [a]
      {:qeq, a, b, rel, r} -> [a, b, rel, r]
      {:qsquash, p, q, r} -> [p, q, r]
      {:qind, a, r, b, h, f, resp, e} -> [a, r, b, h, f, resp, e]
      {:pdiscr, b, p} -> [b, p]
      {:ann, e, a} -> [e, a]
      {:mnat, e, _, p, z, _, s} -> [e, p, z, s]
      {:memp, e, _, p} -> [e, p]
      {:munit, e, _, p, u} -> [e, p, u]
      {:matom, e, _, p, bs} -> [e, p | Enum.map(bs, fn {_, b} -> b end)]
      {:mdata, e, _, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:mwbool, e, _, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:mopt, e, _, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:tensor, a, b} -> [a, b]
      {:addi, a, b} -> [a, b]
      {:muli, a, b} -> [a, b]
      {:addt, a, b} -> [a, b]
      {:toi64, a} -> [a]
      {:packi, a, b} -> [a, b]
      {:word, _, args} -> args
      {:f32, _, args} -> args
      {:nu, _, f} -> [f]
      {:scat, a, b} -> [a, b]
      {:slen, a} -> [a]
      {:seq, a, b} -> [a, b]
      {:bcat, a, b} -> [a, b]
      {:blen, a} -> [a]
      {:beq, a, b} -> [a, b]
      {:xlen, a} -> [a]
      {:xeq, a, b} -> [a, b]
      {:bsub, a, b, c} -> [a, b, c]
      {:bget, a, b} -> [a, b]
      {:aget, a, b} -> [a, b]
      {:bunc, a} -> [a]
      {:bfold, ty, z, f, s} -> [ty, z, f, s]
      {:afold, ty, z, f, s} -> [ty, z, f, s]
      {:sbytes, a} -> [a]
      {:btil, a, b} -> [a, b]
      {:baft, a, b} -> [a, b]
      {:bufty, e} -> [e]
      {:withbuf, e, n, init, r, f} -> [e, n, init, r, f]
      {:buflen, b} -> [b]
      {:bufget, b, i} -> [b, i]
      {:bufset, b, i, v} -> [b, i, v]
      {:bufswap, b, i, v} -> [b, i, v]
      _ -> []
    end
  end

  @doc """
  Immediate child terms of a de Bruijn term, in the same source order as
  `children/1` (parallel to parser spans).
  """
  def db_children(t) do
    case t do
      {:su, a} -> [a]
      {:stream, a} -> [a]
      {:always, a, p, s} -> [a, p, s]
      {:bisim, a, b} -> [a, b]
      {:unf, a, b} -> [a, b]
      {:ucons, a} -> [a]
      {:pi, _, a, _, b} -> [a, b]
      {:lam, _, a, _, b} -> [a, b]
      {:app, a, b} -> [a, b]
      {:prod, a, b} -> [a, b]
      {:pair, a, b} -> [a, b]
      {:letp, e, b} -> [e, b]
      {:idt, ty, a, b} -> [ty, a, b]
      {:rwt, e, p, b} -> [e, p, b]
      {:pathp, _, ty, a, b} -> [ty, a, b]
      {:plam, _, t} -> [t]
      {:papp, p, r} -> [p, r]
      {:coe, r, s, _, a, e} -> [r, s, a, e]
      {:hcom, r, s, _, a, x, _, u0, _, u1, _, c} -> [r, s, a, x, u0, u1, c]
      {:trunc, a} -> [a]
      {:tinc, a} -> [a]
      {:tsquash, x, y, r} -> [x, y, r]
      {:trec, a, b, h, f, e} -> [a, b, h, f, e]
      {:quot, a, r} -> [a, r]
      {:qcls, a} -> [a]
      {:qeq, a, b, rel, r} -> [a, b, rel, r]
      {:qsquash, p, q, r} -> [p, q, r]
      {:qind, a, r, b, h, f, resp, e} -> [a, r, b, h, f, resp, e]
      {:pdiscr, b, p} -> [b, p]
      {:ann, e, a} -> [e, a]
      {:mnat, e, p, z, s} -> [e, p, z, s]
      {:memp, e, p} -> [e, p]
      {:munit, e, p, u} -> [e, p, u]
      {:matom, e, p, bs} -> [e, p | Enum.map(bs, fn {_, b} -> b end)]
      {:mdata, e, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:mwbool, e, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:mopt, e, p, bs} -> [e, p | Enum.map(bs, fn {_, _, b} -> b end)]
      {:tensor, a, b} -> [a, b]
      {:addi, a, b} -> [a, b]
      {:muli, a, b} -> [a, b]
      {:addt, a, b} -> [a, b]
      {:toi64, a} -> [a]
      {:packi, a, b} -> [a, b]
      {:word, _, args} -> args
      {:f32, _, args} -> args
      {:nu, f} -> [f]
      {:scat, a, b} -> [a, b]
      {:slen, a} -> [a]
      {:seq, a, b} -> [a, b]
      {:bcat, a, b} -> [a, b]
      {:blen, a} -> [a]
      {:beq, a, b} -> [a, b]
      {:xlen, a} -> [a]
      {:xeq, a, b} -> [a, b]
      {:bsub, a, b, c} -> [a, b, c]
      {:bget, a, b} -> [a, b]
      {:aget, a, b} -> [a, b]
      {:bunc, a} -> [a]
      {:bfold, ty, z, f, s} -> [ty, z, f, s]
      {:afold, ty, z, f, s} -> [ty, z, f, s]
      {:sbytes, a} -> [a]
      {:btil, a, b} -> [a, b]
      {:baft, a, b} -> [a, b]
      _ -> []
    end
  end

  def to_db(named, env \\ [], scope \\ :standalone)

  def to_db({:var, x}, env, scope) do
    case Enum.find_index(env, &(&1 == x)) do
      nil ->
        case scope do
          {:book, declared, _non_ctors, hidden} ->
            resolve_book_var(x, declared, hidden)

          {:book, declared, _non_ctors} ->
            resolve_book_var(x, declared, MapSet.new())

          {:book, declared} ->
            resolve_book_var(x, declared, MapSet.new())

          _ ->
            {:ok, {:def, x}}
        end

      i ->
        {:ok, {:var, i}}
    end
  end

  def to_db(:typ, _, _), do: {:ok, :typ}
  def to_db(:nat, _, _), do: {:ok, :nat}
  def to_db(:ze, _, _), do: {:ok, :ze}
  def to_db({:nat, n}, _, _) when is_integer(n) and n >= 0, do: {:ok, {:nat, n}}
  def to_db(:unit, _, _), do: {:ok, :unit}
  def to_db(:one, _, _), do: {:ok, :one}
  def to_db(:empty, _, _), do: {:ok, :empty}
  def to_db(:rfl, _, _), do: {:ok, :rfl}
  def to_db(:ivl, _, _), do: {:ok, :ivl}
  def to_db(:i0, _, _), do: {:ok, :i0}
  def to_db(:i1, _, _), do: {:ok, :i1}

  def to_db({:def, n}, _env, {:book, _declared, _non_ctors, hidden}) do
    if MapSet.member?(hidden, n) do
      {:error, "#{n} is internal to the file that declares its quotient"}
    else
      {:ok, {:def, n}}
    end
  end

  def to_db({:def, n}, _, _), do: {:ok, {:def, n}}
  def to_db({:su, t}, env, declared), do: map1(t, env, declared, &{:su, &1})

  def to_db({:pathp, x, ty, a, b}, env, declared) do
    with {:ok, ty1} <- to_db(ty, [x | env], declared),
         {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, {:pathp, x, ty1, a1, b1}}
  end

  def to_db({:plam, x, t}, env, declared) do
    with {:ok, t1} <- to_db(t, [x | env], declared),
         do: {:ok, {:plam, x, t1}}
  end

  def to_db({:papp, p, r}, env, declared), do: map2(p, r, env, declared, &{:papp, &1, &2})

  def to_db({:coe, r, s, i, a, e}, env, declared) do
    with {:ok, r1} <- to_db(r, env, declared),
         {:ok, s1} <- to_db(s, env, declared),
         {:ok, a1} <- to_db(a, [i | env], declared),
         {:ok, e1} <- to_db(e, env, declared),
         do: {:ok, {:coe, r1, s1, i, a1, e1}}
  end

  def to_db({:hcom, r, s, j, a, x, k0, u0, k1, u1, jc, c}, env, declared) do
    with {:ok, r1} <- to_db(r, env, declared),
         {:ok, s1} <- to_db(s, env, declared),
         {:ok, a1} <- to_db(a, [j | env], declared),
         {:ok, x1} <- to_db(x, env, declared),
         {:ok, u01} <- to_db(u0, [k0 | env], declared),
         {:ok, u11} <- to_db(u1, [k1 | env], declared),
         {:ok, c1} <- to_db(c, [jc | env], declared),
         do: {:ok, {:hcom, r1, s1, j, a1, x1, k0, u01, k1, u11, jc, c1}}
  end

  def to_db({:trunc, a}, env, declared), do: map1(a, env, declared, &{:trunc, &1})
  def to_db({:tinc, a}, env, declared), do: map1(a, env, declared, &{:tinc, &1})

  def to_db({:tsquash, x, y, r}, env, declared),
    do: map3(x, y, r, env, declared, &{:tsquash, &1, &2, &3})

  def to_db({:trec, a, b, h, f, e}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         {:ok, h1} <- to_db(h, env, declared),
         {:ok, f1} <- to_db(f, env, declared),
         {:ok, e1} <- to_db(e, env, declared),
         do: {:ok, {:trec, a1, b1, h1, f1, e1}}
  end

  def to_db({:quot, a, r}, env, declared), do: map2(a, r, env, declared, &{:quot, &1, &2})
  def to_db({:qcls, a}, env, declared), do: map1(a, env, declared, &{:qcls, &1})

  def to_db({:qeq, a, b, rel, r}, env, declared),
    do: map4(a, b, rel, r, env, declared, &{:qeq, &1, &2, &3, &4})

  def to_db({:qsquash, p, q, r}, env, declared),
    do: map3(p, q, r, env, declared, &{:qsquash, &1, &2, &3})

  def to_db({:qind, a, r, b, h, f, resp, e}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, r1} <- to_db(r, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         {:ok, h1} <- to_db(h, env, declared),
         {:ok, f1} <- to_db(f, env, declared),
         {:ok, resp1} <- to_db(resp, env, declared),
         {:ok, e1} <- to_db(e, env, declared),
         do: {:ok, {:qind, a1, r1, b1, h1, f1, resp1, e1}}
  end

  def to_db({:pdiscr, b, p}, env, declared),
    do: map2(b, p, env, declared, &{:pdiscr, &1, &2})

  def to_db({:mdata, e, x, p, branches}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, bs} <- to_db_branches(branches, env, declared) do
      {:ok, {:mdata, e1, p1, bs}}
    end
  end

  def to_db({tag, e, x, p, branches}, env, declared) when tag in [:mwbool, :mopt] do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, bs} <- to_db_branches(branches, env, declared) do
      {:ok, {tag, e1, p1, bs}}
    end
  end

  def to_db({:hole, loc}, _, _), do: {:ok, {:hole, loc}}

  def to_db({:pi, q, a, x, b}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, [x | env], declared),
         do: {:ok, {:pi, q, a1, x, b1}}
  end

  def to_db(
        {:lam, :affine, {:var, "I"}, x, t},
        env,
        {:book, _declared, non_ctors, _hidden} = scope
      ) do
    if "I" in env or MapSet.member?(non_ctors, "I") do
      with {:ok, a1} <- to_db({:var, "I"}, env, scope),
           {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:lam, :affine, a1, x, t1}}
    else
      with {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:plam, x, t1}}
    end
  end

  def to_db({:lam, :affine, {:var, "I"}, x, t}, env, {:book, _declared, non_ctors} = scope) do
    if "I" in env or MapSet.member?(non_ctors, "I") do
      with {:ok, a1} <- to_db({:var, "I"}, env, scope),
           {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:lam, :affine, a1, x, t1}}
    else
      with {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:plam, x, t1}}
    end
  end

  def to_db({:lam, :affine, {:var, "I"}, x, t}, env, {:book, declared} = scope) do
    if "I" in env or MapSet.member?(declared, "I") do
      with {:ok, a1} <- to_db({:var, "I"}, env, scope),
           {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:lam, :affine, a1, x, t1}}
    else
      with {:ok, t1} <- to_db(t, [x | env], scope),
           do: {:ok, {:plam, x, t1}}
    end
  end

  def to_db({:lam, :affine, :ivl, x, t}, env, declared) do
    with {:ok, t1} <- to_db(t, [x | env], declared),
         do: {:ok, {:plam, x, t1}}
  end

  def to_db({:lam, q, a, x, t}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, t1} <- to_db(t, [x | env], declared),
         do: {:ok, {:lam, q, a1, x, t1}}
  end

  def to_db({:app, f, a}, env, declared) do
    with {:ok, f1} <- to_db(f, env, declared),
         {:ok, a1} <- to_db(a, env, declared),
         do: {:ok, {:app, f1, a1}}
  end

  def to_db({:mnat, e, x, p, z, y, s}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, z1} <- to_db(z, env, declared),
         {:ok, s1} <- to_db(s, [y | env], declared),
         do: {:ok, {:mnat, e1, p1, z1, s1}}
  end

  def to_db({:memp, e, x, p}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         do: {:ok, {:memp, e1, p1}}
  end

  def to_db({:munit, e, x, p, u}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, u1} <- to_db(u, env, declared),
         do: {:ok, {:munit, e1, p1, u1}}
  end

  def to_db({:idt, a, e1, e2}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, e11} <- to_db(e1, env, declared),
         {:ok, e21} <- to_db(e2, env, declared),
         do: {:ok, {:idt, a1, e11, e21}}
  end

  def to_db({:rwt, eq, x, p, t}, env, declared) do
    with {:ok, eq1} <- to_db(eq, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, t1} <- to_db(t, env, declared),
         do: {:ok, {:rwt, eq1, p1, t1}}
  end

  def to_db({:ann, e, a}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, a1} <- to_db(a, env, declared),
         do: {:ok, {:ann, e1, a1}}
  end

  def to_db({:prod, a, b}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, {:prod, a1, b1}}
  end

  def to_db({:pair, a, b}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, {:pair, a1, b1}}
  end

  # let (a, b) = e in t: b is the nearest binder (0), a is 1.
  def to_db({:letp, e, a, b, t}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, t1} <- to_db(t, [b, a | env], declared),
         do: {:ok, {:letp, e1, t1}}
  end

  def to_db({:stream, a}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared) do
      {:ok, {:nu, {:prod, Muro.Subst.wk(a1), {:var, 0}}}}
    end
  end

  def to_db({:always, a, p, s}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, p1} <- to_db(p, env, declared),
         {:ok, s1} <- to_db(s, env, declared) do
      {:ok, Muro.Subst.always(a1, p1, s1)}
    end
  end

  def to_db({:nu, x, f}, env, declared) do
    with {:ok, f1} <- to_db(f, [x | env], declared), do: {:ok, {:nu, f1}}
  end

  def to_db({:bisim, s, t}, env, declared) do
    with {:ok, s1} <- to_db(s, env, declared),
         {:ok, t1} <- to_db(t, env, declared),
         do: {:ok, {:bisim, s1, t1}}
  end

  def to_db({:ucons, s}, env, declared), do: map1(s, env, declared, &{:ucons, &1})
  def to_db(:atom, _, _), do: {:ok, :atom}
  def to_db({:atom, n}, _, _), do: {:ok, {:atom, n}}
  def to_db(:string, _, _), do: {:ok, :string}
  def to_db({:slit, bin}, _, _) when is_binary(bin), do: {:ok, {:slit, bin}}

  def to_db({:scat, a, b}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, {:scat, a1, b1}}
  end

  def to_db({:slen, a}, env, declared), do: map1(a, env, declared, &{:slen, &1})

  def to_db({:seq, a, b}, env, declared) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, {:seq, a1, b1}}
  end

  def to_db(:bytes, _, _), do: {:ok, :bytes}
  def to_db(:slice, _, _), do: {:ok, :slice}
  def to_db({:blit, bin}, _, _) when is_binary(bin), do: {:ok, {:blit, bin}}
  def to_db({:bcat, a, b}, env, declared), do: map2(a, b, env, declared, &{:bcat, &1, &2})
  def to_db({:blen, a}, env, declared), do: map1(a, env, declared, &{:blen, &1})
  def to_db({:beq, a, b}, env, declared), do: map2(a, b, env, declared, &{:beq, &1, &2})
  def to_db({:xlen, a}, env, declared), do: map1(a, env, declared, &{:xlen, &1})
  def to_db({:xeq, a, b}, env, declared), do: map2(a, b, env, declared, &{:xeq, &1, &2})

  def to_db({:bsub, a, b, c}, env, declared),
    do: map3(a, b, c, env, declared, &{:bsub, &1, &2, &3})

  def to_db({:bufty, e}, env, declared), do: map1(e, env, declared, &{:bufty, &1})

  def to_db({:withbuf, e, n, init, r, f}, env, declared),
    do: map5(e, n, init, r, f, env, declared, &{:withbuf, &1, &2, &3, &4, &5})

  def to_db({:buflen, b}, env, declared), do: map1(b, env, declared, &{:buflen, &1})
  def to_db({:bufget, b, i}, env, declared), do: map2(b, i, env, declared, &{:bufget, &1, &2})

  def to_db({:bufset, b, i, v}, env, declared),
    do: map3(b, i, v, env, declared, &{:bufset, &1, &2, &3})

  def to_db({:bufswap, b, i, v}, env, declared),
    do: map3(b, i, v, env, declared, &{:bufswap, &1, &2, &3})

  def to_db({:bget, a, b}, env, declared), do: map2(a, b, env, declared, &{:bget, &1, &2})
  def to_db({:aget, a, b}, env, declared), do: map2(a, b, env, declared, &{:aget, &1, &2})
  def to_db({:bunc, a}, env, declared), do: map1(a, env, declared, &{:bunc, &1})
  def to_db({:sbytes, a}, env, declared), do: map1(a, env, declared, &{:sbytes, &1})
  def to_db({:btil, a, b}, env, declared), do: map2(a, b, env, declared, &{:btil, &1, &2})
  def to_db({:baft, a, b}, env, declared), do: map2(a, b, env, declared, &{:baft, &1, &2})

  def to_db({:bfold, ty, z, f, s}, env, declared),
    do: map4(ty, z, f, s, env, declared, &{:bfold, &1, &2, &3, &4})

  def to_db({:afold, ty, z, f, s}, env, declared),
    do: map4(ty, z, f, s, env, declared, &{:afold, &1, &2, &3, &4})

  def to_db({:matom, e, x, p, bs}, env, declared) do
    with {:ok, e1} <- to_db(e, env, declared),
         {:ok, p1} <- to_db(p, [x | env], declared),
         {:ok, bs1} <- to_db_atom_branches(bs, env, declared) do
      {:ok, {:matom, e1, p1, bs1}}
    end
  end

  def to_db(:i64, _, _), do: {:ok, :i64}
  def to_db(:f32ty, _, _), do: {:ok, :f32ty}
  def to_db({:toi64, t}, env, declared), do: map1(t, env, declared, &{:toi64, &1})

  def to_db({:tensor, d, s}, env, declared) do
    with {:ok, d1} <- to_db(d, env, declared),
         {:ok, s1} <- to_db(s, env, declared),
         do: {:ok, {:tensor, d1, s1}}
  end

  def to_db({:addi, x, y}, env, declared) do
    with {:ok, x1} <- to_db(x, env, declared),
         {:ok, y1} <- to_db(y, env, declared),
         do: {:ok, {:addi, x1, y1}}
  end

  def to_db({:muli, x, y}, env, declared) do
    with {:ok, x1} <- to_db(x, env, declared),
         {:ok, y1} <- to_db(y, env, declared),
         do: {:ok, {:muli, x1, y1}}
  end

  def to_db({:addt, t, u}, env, declared) do
    with {:ok, t1} <- to_db(t, env, declared),
         {:ok, u1} <- to_db(u, env, declared),
         do: {:ok, {:addt, t1, u1}}
  end

  def to_db({:word, op, args}, env, declared) do
    with {:ok, args1} <- to_db_list(args, env, declared), do: {:ok, {:word, op, args1}}
  end

  def to_db({:f32, op, args}, env, declared) do
    with {:ok, args1} <- to_db_list(args, env, declared), do: {:ok, {:f32, op, args1}}
  end

  def to_db({:packi, x, y}, env, declared) do
    with {:ok, x1} <- to_db(x, env, declared),
         {:ok, y1} <- to_db(y, env, declared),
         do: {:ok, {:packi, x1, y1}}
  end

  def to_db({:unf, s, f}, env, declared) do
    with {:ok, s1} <- to_db(s, env, declared),
         {:ok, f1} <- to_db(f, env, declared),
         do: {:ok, {:unf, s1, f1}}
  end

  def to_db(other, _, _), do: {:error, "bad named term #{inspect(other)}"}

  defp resolve_book_var(x, declared, hidden) do
    cond do
      MapSet.member?(hidden, x) ->
        {:error, "#{x} is internal to the file that declares its quotient"}

      MapSet.member?(declared, x) ->
        {:ok, {:def, x}}

      x == "I" ->
        {:ok, :ivl}

      x == "i0" ->
        {:ok, :i0}

      x == "i1" ->
        {:ok, :i1}

      true ->
        {:ok, {:def, x}}
    end
  end

  defp map1(t, env, declared, f) do
    with {:ok, t1} <- to_db(t, env, declared), do: {:ok, f.(t1)}
  end

  defp map2(a, b, env, declared, f) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         do: {:ok, f.(a1, b1)}
  end

  defp map3(a, b, c, env, declared, f) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         {:ok, c1} <- to_db(c, env, declared),
         do: {:ok, f.(a1, b1, c1)}
  end

  defp map4(a, b, c, d, env, declared, f) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         {:ok, c1} <- to_db(c, env, declared),
         {:ok, d1} <- to_db(d, env, declared),
         do: {:ok, f.(a1, b1, c1, d1)}
  end

  defp map5(a, b, c, d, e, env, declared, f) do
    with {:ok, a1} <- to_db(a, env, declared),
         {:ok, b1} <- to_db(b, env, declared),
         {:ok, c1} <- to_db(c, env, declared),
         {:ok, d1} <- to_db(d, env, declared),
         {:ok, e1} <- to_db(e, env, declared),
         do: {:ok, f.(a1, b1, c1, d1, e1)}
  end

  defp to_db_list(ts, env, declared) do
    Enum.reduce_while(ts, {:ok, []}, fn t, {:ok, acc} ->
      case to_db(t, env, declared) do
        {:ok, t1} -> {:cont, {:ok, acc ++ [t1]}}
        err -> {:halt, err}
      end
    end)
  end

  defp to_db_atom_branches(branches, env, declared) do
    Enum.reduce_while(branches, {:ok, []}, fn {name, body}, {:ok, acc} ->
      case to_db(body, env, declared) do
        {:ok, b} -> {:cont, {:ok, acc ++ [{name, b}]}}
        err -> {:halt, err}
      end
    end)
  end

  defp to_db_branches(branches, env, declared) do
    hidden =
      case declared do
        {:book, _, _, h} -> h
        _ -> MapSet.new()
      end

    Enum.reduce_while(branches, {:ok, []}, fn {cname, binders, body}, {:ok, acc} ->
      if is_binary(cname) and MapSet.member?(hidden, cname) do
        {:halt, {:error, "#{cname} is internal to the file that declares its quotient"}}
      else
        env1 = Enum.reverse(binders) ++ env

        case to_db(body, env1, declared) do
          {:ok, b} -> {:cont, {:ok, acc ++ [{cname, length(binders), b}]}}
          err -> {:halt, err}
        end
      end
    end)
  end

  def def_to_db(%{name: n, mode: m, type: ty, body: bo} = d, scope \\ :standalone) do
    with {:ok, ty1} <- to_db(ty, [], scope),
         {:ok, bo1} <- to_db(bo, [], scope) do
      base = %{name: n, mode: m, type: ty1, body: bo1}

      base =
        if Map.has_key?(d, :export) do
          Map.put(base, :export, d.export)
        else
          base
        end

      base = if Map.has_key?(d, :loc), do: Map.put(base, :loc, d.loc), else: base

      base =
        if Map.has_key?(d, :body_span), do: Map.put(base, :body_span, d.body_span), else: base

      base =
        if Map.has_key?(d, :type_span), do: Map.put(base, :type_span, d.type_span), else: base

      # The declaring file stays, so a dependency line can tell an
      # entry-file definition from one that arrived by import.
      base = if Map.has_key?(d, :file), do: Map.put(base, :file, d.file), else: base
      {:ok, base}
    end
  end

  def data_to_db(%{name: n, params: params, ctors: ctors} = d, scope \\ :standalone) do
    indices = Map.get(d, :indices, [])

    with {:ok, params1} <- params_to_db(params, scope),
         {:ok, indices1} <- params_to_db(indices, scope),
         {:ok, ctors1} <- ctors_to_db(params, ctors, scope) do
      base = %{kind: :data, name: n, params: params1, indices: indices1, ctors: ctors1}
      base = if Map.get(d, :unboxed) == true, do: Map.put(base, :unboxed, true), else: base
      {:ok, if(Map.has_key?(d, :loc), do: Map.put(base, :loc, d.loc), else: base)}
    end
  end

  defp params_to_db(params, declared) do
    Enum.reduce_while(params, {:ok, []}, fn {q, x, a}, {:ok, acc} ->
      case to_db(a, [], declared) do
        {:ok, a1} -> {:cont, {:ok, acc ++ [{q, x, a1}]}}
        err -> {:halt, err}
      end
    end)
  end

  defp ctors_to_db(params, ctors, declared) do
    Enum.reduce_while(ctors, {:ok, []}, fn %{name: cn, type: ty} = ctor, {:ok, acc} ->
      wrapped =
        Enum.reduce(Enum.reverse(params), ty, fn {q, x, a}, t ->
          {:pi, q, a, x, t}
        end)

      case to_db(wrapped, [], declared) do
        {:ok, ty1} ->
          base = %{name: cn, type: ty1}
          bounds = Map.get(ctor, :bounds, %{})

          row =
            if bounds == %{} do
              base
            else
              Map.put(base, :bounds, bounds)
            end

          {:cont, {:ok, acc ++ [row]}}

        err ->
          {:halt, err}
      end
    end)
  end

  # Definitions, data types, and constructors are one name space
  # (`infer_def`). A second declaration with a name already used is a
  # different entry, and a match can then skip the branch it should check.
  @doc """
  Convert a named book to de Bruijn.

  `params: :closed` (the default) refuses a `param`: it is supplied by
  a file that imports this one. `params: :open` keeps each param as an
  assumption. Its type is converted and it has no body. Only the exunit
  path passes `:open`.
  """
  def book_to_db(book, opts \\ []) when is_list(book) and is_list(opts) do
    book = Muro.Doc.strip(book)
    params_mode = Keyword.get(opts, :params, :closed)

    case Keyword.get(opts, :hidden, :refuse) do
      :collect ->
        with :ok <- unique_names(book),
             {:ok, db} <- book_to_db_entries(book, params_mode, false) do
          {:ok, db, Muro.Ast.Visibility.collect_book(book)}
        end

      _ ->
        with :ok <- unique_names(book),
             :ok <- Muro.Ast.Visibility.check_book(book) do
          book_to_db_entries(book, params_mode, true)
        end
    end
  end

  # A doc is outline text. The kernel book does not carry it.
  defp drop_rule_docs(%{rules: rules} = d) when is_list(rules) do
    %{d | rules: Enum.map(rules, &Map.delete(&1, :doc))}
  end

  defp drop_rule_docs(d), do: d

  defp book_to_db_entries(book, params_mode, enforce_hidden?) do
    base_scope = book_scope(book)
    internals = if enforce_hidden?, do: internal_files(book), else: %{}

    Enum.reduce_while(book, {:ok, []}, fn d, {:ok, acc} ->
      scope = if enforce_hidden?, do: scope_for(base_scope, d, internals), else: base_scope

      result =
        cond do
          Map.get(d, :kind) == :doc ->
            :drop

          Map.get(d, :kind) == :import ->
            {:error, import_left(d)}

          Map.get(d, :kind) == :param and params_mode == :open ->
            param_to_db(d, scope)

          Map.get(d, :kind) == :param ->
            {:error, param_left(d)}

          Map.get(d, :kind) == :axiom ->
            axiom_to_db(d, scope)

          Map.get(d, :kind) == :data ->
            data_to_db(d, scope)

          Map.get(d, :kind) == :family ->
            {:ok, drop_rule_docs(d)}

          Map.get(d, :kind) in [
            :session,
            :conform,
            :place,
            :scheme,
            :move,
            :endpoint,
            :read,
            :meet,
            :temporal,
            :contract,
            :talk,
            :choreography,
            :repr,
            :seat,
            :link,
            :relay,
            :prefix
          ] ->
            {:ok, d}

          true ->
            def_to_db(d, scope)
        end

      case result do
        :drop -> {:cont, {:ok, acc}}
        {:ok, d1} -> {:cont, {:ok, [d1 | acc]}}
        err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      err -> err
    end
  end

  defp unique_names(book) do
    book
    |> Enum.reduce_while(%{}, fn d, seen ->
      case take_names(seen, d, entry_names(d)) do
        {:ok, seen1} -> {:cont, seen1}
        {:error, msg} -> {:halt, {:error, msg}}
      end
    end)
    |> case do
      {:error, _} = err -> err
      %{} -> :ok
    end
  end

  defp entry_names(%{kind: :import}), do: []
  defp entry_names(%{kind: :doc}), do: []
  defp entry_names(%{kind: :move}), do: []
  # A repr names the data type again. The data entry already owns that name.
  defp entry_names(%{kind: :repr}), do: []
  # A contract names a family that already has a name. It does not take one.
  defp entry_names(%{kind: :contract}), do: []

  defp entry_names(%{kind: :data, name: name, ctors: ctors} = d) do
    loc = Map.get(d, :loc)
    [{name, loc} | Enum.map(ctors, &{&1.name, Map.get(&1, :loc, loc)})]
  end

  defp entry_names(%{name: name} = d), do: [{name, Map.get(d, :loc)}]

  defp take_names(seen, _d, []), do: {:ok, seen}

  defp take_names(seen, d, [{name, loc} | names]) do
    here = name_prefix(d, loc)

    case Map.fetch(seen, name) do
      {:ok, prev} ->
        {:error, "#{prev}duplicate name #{name}\n#{here}duplicate name #{name}"}

      :error ->
        take_names(Map.put(seen, name, here), d, names)
    end
  end

  # A prelude line must not look like `line:col`. `Load` prefixes every
  # such line with the file it is checking.
  defp name_prefix(%{prelude: true}, {line, col}) when is_integer(line) and is_integer(col) do
    "prelude:#{line}:#{col}: "
  end

  defp name_prefix(_d, loc), do: Muro.Print.loc_prefix(loc)

  defp import_left(%{loc: {line, col}}) do
    "#{line}:#{col}: import is resolved from a file"
  end

  defp import_left(_), do: "import is resolved from a file"

  # Names of a quotient's raw carrier, its constructors, and the other
  # `quotient_internal` helpers. A declaration may mention them only when
  # it is in the file that declared the quotient. Importers keep the
  # cross-file surface (`Q-rec`, `Q-elimPath`, point and equation
  # constructors) and cannot name the carrier.
  @doc false
  def internal_files(book) when is_list(book) do
    Enum.reduce(book, %{}, fn d, acc ->
      if Map.get(d, :quotient_internal) == true or Map.get(d, :quotient_raw) == true do
        file = Map.get(d, :file)

        Enum.reduce(entry_names(d), acc, fn {name, _}, acc ->
          Map.put(acc, name, file)
        end)
      else
        acc
      end
    end)
  end

  defp scope_for({:book, all, non_ctors}, d, internal_files) do
    hidden = hidden_internal_names(internal_files, Map.get(d, :file))

    {:book, MapSet.difference(all, hidden), MapSet.difference(non_ctors, hidden), hidden}
  end

  @doc false
  def hidden_internal_names(internal_files, file) when is_map(internal_files) do
    Enum.reduce(internal_files, MapSet.new(), fn {name, owner}, acc ->
      if owner != file, do: MapSet.put(acc, name), else: acc
    end)
  end

  @doc """
  Returns the book-level resolution scope for `to_db/3`.

  Tracks all declared names (including data constructors) separately from
  non-constructor declarations so a value constructor named `I` (such as
  `Bit`'s `I` in `std:suc_bin.muro`) remains a constructor in terms while
  `λ (i : I) → t` still lowers to a path abstraction.
  """
  def book_scope(book) when is_list(book) do
    {all, non_ctors} =
      Enum.reduce(book, {MapSet.new(), MapSet.new()}, fn d, {all_acc, non_ctor_acc} ->
        all_next =
          Enum.reduce(entry_names(d), all_acc, fn {name, _}, set -> MapSet.put(set, name) end)

        non_ctor_next =
          Enum.reduce(non_ctor_entry_names(d), non_ctor_acc, fn name, set ->
            MapSet.put(set, name)
          end)

        {all_next, non_ctor_next}
      end)

    {:book, all, non_ctors}
  end

  defp non_ctor_entry_names(%{kind: :data, name: name}), do: [name]
  defp non_ctor_entry_names(d), do: Enum.map(entry_names(d), &elem(&1, 0))

  defp param_to_db(%{type: ty} = d, declared) do
    case to_db(ty, [], declared) do
      {:ok, ty1} -> {:ok, %{d | type: ty1}}
      err -> err
    end
  end

  # An axiom has a type and no body. The file stays, so a dependency
  # line can name the book the axiom was declared in.
  defp axiom_to_db(%{type: ty} = d, declared) do
    case to_db(ty, [], declared) do
      {:ok, ty1} -> {:ok, %{d | type: ty1}}
      err -> err
    end
  end

  defp param_left(d) do
    "#{Muro.Print.loc_prefix(Map.get(d, :loc))}param #{d.name} is supplied by a file that imports this one"
  end

  # Atom literals written in the book, first occurrence first.
  # Binder names are not atoms. Nothing absent from the book is added.
  def atoms(book) when is_list(book) do
    Enum.reduce(book, [], fn
      %{kind: :import}, acc ->
        acc

      %{kind: :param, type: ty}, acc ->
        atoms_in(ty, acc)

      %{kind: :axiom, type: ty}, acc ->
        atoms_in(ty, acc)

      %{kind: :data, params: params, ctors: ctors} = d, acc ->
        acc = atoms_in(params, acc)
        acc = atoms_in(Map.get(d, :indices, []), acc)
        Enum.reduce(ctors, acc, fn c, acc -> atoms_in(c.type, acc) end)

      %{kind: :relay}, acc ->
        acc

      %{type: ty, body: bo}, acc ->
        atoms_in(bo, atoms_in(ty, acc))

      _, acc ->
        acc
    end)
  end

  defp atoms_in({:atom, n}, acc) when is_binary(n), do: remember_atom(acc, n)

  defp atoms_in({:matom, e, x, p, bs}, acc) when is_binary(x) and is_list(bs) do
    Enum.reduce(bs, atoms_in(p, atoms_in(e, acc)), fn {n, b}, acc ->
      atoms_in(b, remember_atom(acc, n))
    end)
  end

  defp atoms_in({:matom, e, p, bs}, acc) when is_list(bs) do
    Enum.reduce(bs, atoms_in(p, atoms_in(e, acc)), fn {n, b}, acc ->
      atoms_in(b, remember_atom(acc, n))
    end)
  end

  defp atoms_in(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &atoms_child/2)
  end

  defp atoms_in(t, acc) when is_list(t), do: Enum.reduce(t, acc, &atoms_in/2)
  defp atoms_in(_, acc), do: acc

  defp atoms_child({:atom, n}, acc) when is_binary(n), do: remember_atom(acc, n)
  defp atoms_child({:matom, _, _, _, _} = t, acc), do: atoms_in(t, acc)
  defp atoms_child({:matom, _, _, _} = t, acc), do: atoms_in(t, acc)
  defp atoms_child(t, acc) when is_tuple(t) or is_list(t), do: atoms_in(t, acc)
  defp atoms_child(_, acc), do: acc

  defp remember_atom(acc, n) do
    if n in acc, do: acc, else: acc ++ [n]
  end

  @doc """
  Simultaneous capture-avoiding substitution on named FOAS terms.

  Replaces free `{:var, name}` occurrences whose `name` is in `map`,
  respecting binder shadowing across all named binding forms and
  alpha-renaming any binder whose name occurs free in an active
  replacement term.
  """
  def subst_named(term, map) when is_map(map) do
    clean = Map.filter(map, fn {k, _v} -> is_binary(k) and k != "_" end)
    if map_size(clean) == 0, do: term, else: do_subst_named(term, clean)
  end

  def subst_named(term, x, val) when is_binary(x) and x != "_",
    do: subst_named(term, %{x => val})

  def subst_named(term, _x, _val), do: term

  defp do_subst_named({:var, x} = t, map) when is_binary(x), do: Map.get(map, x, t)
  defp do_subst_named({:def, _} = t, _map), do: t
  defp do_subst_named({:hole, _} = t, _map), do: t

  defp do_subst_named({tag, q, a, x, b}, map) when tag in [:pi, :lam] do
    {x1, b1} = subst_under_binder(x, b, map)
    {tag, q, do_subst_named(a, map), x1, b1}
  end

  defp do_subst_named({:pathp, x, ty, l, r}, map) do
    {x1, ty1} = subst_under_binder(x, ty, map)
    {:pathp, x1, ty1, do_subst_named(l, map), do_subst_named(r, map)}
  end

  defp do_subst_named({:plam, x, t}, map) do
    {x1, t1} = subst_under_binder(x, t, map)
    {:plam, x1, t1}
  end

  defp do_subst_named({:nu, x, f}, map) do
    {x1, f1} = subst_under_binder(x, f, map)
    {:nu, x1, f1}
  end

  defp do_subst_named({:letp, e, a, b, t}, map) do
    {[a1, b1], t1} = subst_under_binders([a, b], t, map)
    {:letp, do_subst_named(e, map), a1, b1, t1}
  end

  defp do_subst_named({:rwt, eq, x, p, t}, map) do
    {x1, p1} = subst_under_binder(x, p, map)
    {:rwt, do_subst_named(eq, map), x1, p1, do_subst_named(t, map)}
  end

  defp do_subst_named({:munit, e, x, p, u}, map) do
    {x1, p1} = subst_under_binder(x, p, map)
    {:munit, do_subst_named(e, map), x1, p1, do_subst_named(u, map)}
  end

  defp do_subst_named({:mnat, e, x, p, z, y, s}, map) do
    {x1, p1} = subst_under_binder(x, p, map)
    {y1, s1} = subst_under_binder(y, s, map)
    {:mnat, do_subst_named(e, map), x1, p1, do_subst_named(z, map), y1, s1}
  end

  defp do_subst_named({:memp, e, x, p}, map) do
    {x1, p1} = subst_under_binder(x, p, map)
    {:memp, do_subst_named(e, map), x1, p1}
  end

  defp do_subst_named({tag, e, x, p, bs}, map) when tag in [:mdata, :mwbool, :mopt] do
    {x1, p1} = subst_under_binder(x, p, map)

    bs1 =
      Enum.map(bs, fn
        {c, binders, body} when is_list(binders) ->
          {binders1, body1} = subst_under_binders(binders, body, map)
          {c, binders1, body1}

        {c, ar, body} ->
          {c, ar, do_subst_named(body, map)}
      end)

    {tag, do_subst_named(e, map), x1, p1, bs1}
  end

  defp do_subst_named({:matom, e, x, p, bs}, map) do
    {x1, p1} = subst_under_binder(x, p, map)
    bs1 = Enum.map(bs, fn {aname, body} -> {aname, do_subst_named(body, map)} end)
    {:matom, do_subst_named(e, map), x1, p1, bs1}
  end

  defp do_subst_named({:coe, r, s, i, a, e}, map) do
    {i1, a1} = subst_under_binder(i, a, map)
    {:coe, do_subst_named(r, map), do_subst_named(s, map), i1, a1, do_subst_named(e, map)}
  end

  defp do_subst_named({:hcom, r, s, j, a, y, k0, u0, k1, u1, jc, c}, map) do
    {j1, a1} = subst_under_binder(j, a, map)
    {k01, u01} = subst_under_binder(k0, u0, map)
    {k11, u11} = subst_under_binder(k1, u1, map)
    {jc1, c1} = subst_under_binder(jc, c, map)

    {:hcom, do_subst_named(r, map), do_subst_named(s, map), j1, a1, do_subst_named(y, map), k01,
     u01, k11, u11, jc1, c1}
  end

  defp do_subst_named({:word, op, args}, map),
    do: {:word, op, Enum.map(args, &do_subst_named(&1, map))}

  defp do_subst_named({:f32, op, args}, map),
    do: {:f32, op, Enum.map(args, &do_subst_named(&1, map))}

  defp do_subst_named(t, map) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&do_subst_named(&1, map)) |> List.to_tuple()
  end

  defp do_subst_named(t, map) when is_list(t), do: Enum.map(t, &do_subst_named(&1, map))
  defp do_subst_named(other, _map), do: other

  defp subst_under_binder(x, body, map) do
    {[x1], body1} = subst_under_binders([x], body, map)
    {x1, body1}
  end

  defp subst_under_binders(binders, body, map) do
    map1 =
      Enum.reduce(binders, map, fn
        b, acc when is_binary(b) -> Map.delete(acc, b)
        _, acc -> acc
      end)

    if map_size(map1) == 0 do
      {binders, body}
    else
      bound0 = Enum.reduce(binders, MapSet.new(), &put_named_binder(&2, &1))
      body_fvs = named_free_vars(body, bound0)
      active = Map.filter(map1, fn {k, _v} -> MapSet.member?(body_fvs, k) end)

      if map_size(active) == 0 do
        {binders, body}
      else
        fv_vals =
          Enum.reduce(active, MapSet.new(), fn {_k, v}, acc ->
            MapSet.union(acc, named_free_vars(v, MapSet.new()))
          end)

        avoid =
          body
          |> named_all_names(MapSet.new())
          |> MapSet.union(fv_vals)
          |> MapSet.union(bound0)

        {rev_binders, _avoid, rename_map} =
          Enum.reduce(binders, {[], avoid, %{}}, fn b, {acc_bs, acc_avoid, acc_ren} ->
            if is_binary(b) and b != "_" and MapSet.member?(fv_vals, b) do
              b1 = fresh_binder_name(b, acc_avoid)
              {[b1 | acc_bs], MapSet.put(acc_avoid, b1), Map.put(acc_ren, b, {:var, b1})}
            else
              {[b | acc_bs], acc_avoid, acc_ren}
            end
          end)

        next_map = Map.merge(active, rename_map)
        {Enum.reverse(rev_binders), do_subst_named(body, next_map)}
      end
    end
  end

  defp put_named_binder(set, b) when is_binary(b) and b != "_", do: MapSet.put(set, b)
  defp put_named_binder(set, _b), do: set

  defp fresh_binder_name(base, avoid), do: fresh_binder_name(base, 1, avoid)

  defp fresh_binder_name(base, n, avoid) do
    cand = "#{base}#{n}"
    if MapSet.member?(avoid, cand), do: fresh_binder_name(base, n + 1, avoid), else: cand
  end

  defp named_free_vars(term, bound), do: named_free_vars(term, bound, MapSet.new())

  defp named_free_vars({:var, x}, bound, acc) when is_binary(x) do
    if MapSet.member?(bound, x), do: acc, else: MapSet.put(acc, x)
  end

  defp named_free_vars({:def, _}, _bound, acc), do: acc
  defp named_free_vars({:hole, _}, _bound, acc), do: acc

  defp named_free_vars({tag, _q, a, x, b}, bound, acc) when tag in [:pi, :lam] do
    acc = named_free_vars(a, bound, acc)
    named_free_vars(b, put_named_binder(bound, x), acc)
  end

  defp named_free_vars({:pathp, x, ty, l, r}, bound, acc) do
    acc = named_free_vars(ty, put_named_binder(bound, x), acc)
    acc = named_free_vars(l, bound, acc)
    named_free_vars(r, bound, acc)
  end

  defp named_free_vars({:plam, x, t}, bound, acc),
    do: named_free_vars(t, put_named_binder(bound, x), acc)

  defp named_free_vars({:nu, x, f}, bound, acc),
    do: named_free_vars(f, put_named_binder(bound, x), acc)

  defp named_free_vars({:letp, e, a, b, t}, bound, acc) do
    acc = named_free_vars(e, bound, acc)
    named_free_vars(t, bound |> put_named_binder(a) |> put_named_binder(b), acc)
  end

  defp named_free_vars({:rwt, eq, x, p, t}, bound, acc) do
    acc = named_free_vars(eq, bound, acc)
    acc = named_free_vars(p, put_named_binder(bound, x), acc)
    named_free_vars(t, bound, acc)
  end

  defp named_free_vars({:munit, e, x, p, u}, bound, acc) do
    acc = named_free_vars(e, bound, acc)
    acc = named_free_vars(p, put_named_binder(bound, x), acc)
    named_free_vars(u, bound, acc)
  end

  defp named_free_vars({:mnat, e, x, p, z, y, s}, bound, acc) do
    acc = named_free_vars(e, bound, acc)
    acc = named_free_vars(p, put_named_binder(bound, x), acc)
    acc = named_free_vars(z, bound, acc)
    named_free_vars(s, put_named_binder(bound, y), acc)
  end

  defp named_free_vars({:memp, e, x, p}, bound, acc) do
    acc = named_free_vars(e, bound, acc)
    named_free_vars(p, put_named_binder(bound, x), acc)
  end

  defp named_free_vars({tag, e, x, p, bs}, bound, acc) when tag in [:mdata, :mwbool, :mopt] do
    acc = named_free_vars(e, bound, acc)
    acc = named_free_vars(p, put_named_binder(bound, x), acc)

    Enum.reduce(bs, acc, fn
      {_c, binders, body}, a when is_list(binders) ->
        bbound = Enum.reduce(binders, bound, &put_named_binder(&2, &1))
        named_free_vars(body, bbound, a)

      {_c, _ar, body}, a ->
        named_free_vars(body, bound, a)
    end)
  end

  defp named_free_vars({:matom, e, x, p, bs}, bound, acc) do
    acc = named_free_vars(e, bound, acc)
    acc = named_free_vars(p, put_named_binder(bound, x), acc)
    Enum.reduce(bs, acc, fn {_aname, body}, a -> named_free_vars(body, bound, a) end)
  end

  defp named_free_vars({:coe, r, s, i, a, e}, bound, acc) do
    acc = named_free_vars(r, bound, acc)
    acc = named_free_vars(s, bound, acc)
    acc = named_free_vars(a, put_named_binder(bound, i), acc)
    named_free_vars(e, bound, acc)
  end

  defp named_free_vars({:hcom, r, s, j, a, y, k0, u0, k1, u1, jc, c}, bound, acc) do
    acc = named_free_vars(r, bound, acc)
    acc = named_free_vars(s, bound, acc)
    acc = named_free_vars(a, put_named_binder(bound, j), acc)
    acc = named_free_vars(y, bound, acc)
    acc = named_free_vars(u0, put_named_binder(bound, k0), acc)
    acc = named_free_vars(u1, put_named_binder(bound, k1), acc)
    named_free_vars(c, put_named_binder(bound, jc), acc)
  end

  defp named_free_vars({:word, _op, args}, bound, acc),
    do: Enum.reduce(args, acc, &named_free_vars(&1, bound, &2))

  defp named_free_vars({:f32, _op, args}, bound, acc),
    do: Enum.reduce(args, acc, &named_free_vars(&1, bound, &2))

  defp named_free_vars(t, bound, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &named_free_vars(&1, bound, &2))
  end

  defp named_free_vars(t, bound, acc) when is_list(t),
    do: Enum.reduce(t, acc, &named_free_vars(&1, bound, &2))

  defp named_free_vars(_other, _bound, acc), do: acc

  defp named_all_names({:var, x}, acc) when is_binary(x), do: MapSet.put(acc, x)
  defp named_all_names({:def, x}, acc) when is_binary(x), do: MapSet.put(acc, x)
  defp named_all_names({:hole, _}, acc), do: acc

  defp named_all_names({tag, _q, a, x, b}, acc) when tag in [:pi, :lam] do
    acc = put_named_binder(acc, x)
    named_all_names(b, named_all_names(a, acc))
  end

  defp named_all_names({:pathp, x, ty, l, r}, acc) do
    acc = put_named_binder(acc, x)
    named_all_names(r, named_all_names(l, named_all_names(ty, acc)))
  end

  defp named_all_names({:plam, x, t}, acc), do: named_all_names(t, put_named_binder(acc, x))
  defp named_all_names({:nu, x, f}, acc), do: named_all_names(f, put_named_binder(acc, x))

  defp named_all_names({:letp, e, a, b, t}, acc) do
    acc = acc |> put_named_binder(a) |> put_named_binder(b)
    named_all_names(t, named_all_names(e, acc))
  end

  defp named_all_names({:rwt, eq, x, p, t}, acc) do
    acc = put_named_binder(acc, x)
    named_all_names(t, named_all_names(p, named_all_names(eq, acc)))
  end

  defp named_all_names({:munit, e, x, p, u}, acc) do
    acc = put_named_binder(acc, x)
    named_all_names(u, named_all_names(p, named_all_names(e, acc)))
  end

  defp named_all_names({:mnat, e, x, p, z, y, s}, acc) do
    acc = acc |> put_named_binder(x) |> put_named_binder(y)
    named_all_names(s, named_all_names(z, named_all_names(p, named_all_names(e, acc))))
  end

  defp named_all_names({:memp, e, x, p}, acc) do
    acc = put_named_binder(acc, x)
    named_all_names(p, named_all_names(e, acc))
  end

  defp named_all_names({tag, e, x, p, bs}, acc) when tag in [:mdata, :mwbool, :mopt] do
    acc = named_all_names(p, named_all_names(e, put_named_binder(acc, x)))

    Enum.reduce(bs, acc, fn
      {_c, binders, body}, a when is_list(binders) ->
        a = Enum.reduce(binders, a, &put_named_binder(&2, &1))
        named_all_names(body, a)

      {_c, _ar, body}, a ->
        named_all_names(body, a)
    end)
  end

  defp named_all_names({:matom, e, x, p, bs}, acc) do
    acc = named_all_names(p, named_all_names(e, put_named_binder(acc, x)))
    Enum.reduce(bs, acc, fn {_aname, body}, a -> named_all_names(body, a) end)
  end

  defp named_all_names({:coe, r, s, i, a, e}, acc) do
    acc = put_named_binder(acc, i)
    named_all_names(e, named_all_names(a, named_all_names(s, named_all_names(r, acc))))
  end

  defp named_all_names({:hcom, r, s, j, a, y, k0, u0, k1, u1, jc, c}, acc) do
    acc =
      acc
      |> put_named_binder(j)
      |> put_named_binder(k0)
      |> put_named_binder(k1)
      |> put_named_binder(jc)

    acc = named_all_names(r, acc)
    acc = named_all_names(s, acc)
    acc = named_all_names(a, acc)
    acc = named_all_names(y, acc)
    acc = named_all_names(u0, acc)
    acc = named_all_names(u1, acc)
    named_all_names(c, acc)
  end

  defp named_all_names({:word, _op, args}, acc), do: Enum.reduce(args, acc, &named_all_names/2)
  defp named_all_names({:f32, _op, args}, acc), do: Enum.reduce(args, acc, &named_all_names/2)

  defp named_all_names(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &named_all_names/2)
  end

  defp named_all_names(t, acc) when is_list(t), do: Enum.reduce(t, acc, &named_all_names/2)
  defp named_all_names(_other, acc), do: acc
end
