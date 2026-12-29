defmodule Muro.Deriv do
  @moduledoc """
  Brzozowski derivatives of session protocols.

  This module is the Elixir mirror of:

  - `agda/Muro/Prefix.agda` and `agda/Muro/Deriv.agda` for the finite protocol
    fragment (`end`, `send`, `recv`, `dsend`, `drecv`, `esend`, `erecv`,
    `isend`, `irecv`, `choose`, `branch`, and `case`).
  - `agda/Muro/Rec.agda`, `agda/Muro/DerivRec.agda`, and
    `agda/Muro/DerivAdeq.agda` for guarded recursive protocols compiled to a
    finite node table (`end`, `send`, `recv`, `choose`, `branch`, `rec`, and
    `svar`).

  `Muro.Prefix` decides prefix evidence through this module, using `delta/3`
  on finite protocols, `load_s/1` and `delta_rec/4` on closed guarded
  recursive protocols in the table fragment, and `delta_ext/4` (lexical
  mu-frame restoration plus `delta/3`) for surface extensions the Agda
  development does not yet model (named continuations, numeric positions, and
  guarded recursion combined with dependent, evidence, indexed, or `case`
  heads).
  """

  alias Muro.Session

  @type dir :: :send | :recv
  @type bit :: :b0 | :b1
  @type move ::
          {:say, dir(), term(), term()}
          | {:sel, dir(), bit()}
          | {dir(), :data, term()}
          | {dir(), :data, term(), term()}
          | {dir(), :pick, bit()}
          | {dir(), :pick, bit(), term()}

  @type slot ::
          :s_end
          | {:s_send, term(), non_neg_integer()}
          | {:s_recv, term(), non_neg_integer()}
          | {:s_choose, non_neg_integer(), non_neg_integer()}
          | {:s_branch, non_neg_integer(), non_neg_integer()}
          | :s_inert

  @type table :: [slot()]

  # ------------------------------------------------------------------------
  # Normalization of payload declarations and moves
  # ------------------------------------------------------------------------

  @doc false
  def decls(book) when is_list(book), do: Session.payload_decls(book)
  def decls(decls) when is_map(decls), do: decls

  @doc false
  def normalize_move({:say, :out, ty, val}), do: {:say, :send, ty, val}
  def normalize_move({:say, :inn, ty, val}), do: {:say, :recv, ty, val}
  def normalize_move({:say, dir, ty, val}) when dir in [:send, :recv], do: {:say, dir, ty, val}
  def normalize_move({:sel, :out, b}), do: {:sel, :send, b}
  def normalize_move({:sel, :inn, b}), do: {:sel, :recv, b}
  def normalize_move({:sel, dir, b}) when dir in [:send, :recv], do: {:sel, dir, b}
  def normalize_move({dir, :data, val}) when dir in [:send, :recv], do: {:say, dir, :any, val}

  def normalize_move({dir, :data, val, _loc}) when dir in [:send, :recv],
    do: {:say, dir, :any, val}

  def normalize_move({dir, :pick, b}) when dir in [:send, :recv], do: {:sel, dir, b}
  def normalize_move({dir, :pick, b, _loc}) when dir in [:send, :recv], do: {:sel, dir, b}
  def normalize_move(other), do: other

  @doc """
  Flip the direction of a move (`Muro.Deriv.flip` / `Muro.DerivRec.flip`).
  """
  def flip(move) do
    case normalize_move(move) do
      {:say, :send, ty, val} -> {:say, :recv, ty, val}
      {:say, :recv, ty, val} -> {:say, :send, ty, val}
      {:sel, :send, b} -> {:sel, :recv, b}
      {:sel, :recv, b} -> {:sel, :send, b}
    end
  end

  @doc """
  Dual of a protocol (`Muro.Dual.dual` / `Muro.Rec.dualS`).
  """
  def dual(proto), do: Session.dual(proto)

  # ------------------------------------------------------------------------
  # Fragment classification
  # ------------------------------------------------------------------------

  @doc """
  True when `proto` uses only the 12 finite constructors of `Muro.Session.Proto`.
  """
  def finite?(:end), do: true
  def finite?({:send, _ty, s}), do: finite?(s)
  def finite?({:recv, _ty, s}), do: finite?(s)
  def finite?({:dsend, _x, _ty, s}), do: finite?(s)
  def finite?({:drecv, _x, _ty, s}), do: finite?(s)
  def finite?({:esend, _x, _e, s}), do: finite?(s)
  def finite?({:erecv, _x, _e, s}), do: finite?(s)
  def finite?({:isend, _x, s, t}), do: finite?(s) and finite?(t)
  def finite?({:irecv, _x, s, t}), do: finite?(s) and finite?(t)
  def finite?({:choose, s, t}), do: finite?(s) and finite?(t)
  def finite?({:branch, s, t}), do: finite?(s) and finite?(t)

  def finite?({:case, _scrut, arms}) when is_list(arms) do
    Enum.all?(arms, fn {_c, s} -> finite?(s) end)
  end

  def finite?(_), do: false

  @doc """
  True when `proto` lies in the guarded-recursive `LiveC` fragment of
  `Muro.DerivRec` and `Muro.DerivAdeq`: `end`, `send`, `recv`, `choose`,
  `branch`, `rec`, and `svar`.
  """
  def rec_table_fragment?(:end), do: true
  def rec_table_fragment?({:send, _ty, s}), do: rec_table_fragment?(s)
  def rec_table_fragment?({:recv, _ty, s}), do: rec_table_fragment?(s)
  def rec_table_fragment?({:choose, s, t}), do: rec_table_fragment?(s) and rec_table_fragment?(t)
  def rec_table_fragment?({:branch, s, t}), do: rec_table_fragment?(s) and rec_table_fragment?(t)
  def rec_table_fragment?({:rec, _x, s}), do: rec_table_fragment?(s)
  def rec_table_fragment?({:svar, _x}), do: true
  def rec_table_fragment?(_), do: false

  # ------------------------------------------------------------------------
  # Closed Nat index environments (`Muro.Prefix.CIdx`, `subProto`, `subDep`)
  # ------------------------------------------------------------------------

  @doc false
  def lookup_c(_x, []), do: :none

  def lookup_c(x, [{y, n} | rest]) do
    if name_eq?(x, y), do: {:ok, n}, else: lookup_c(x, rest)
  end

  @doc false
  def drop_c(_x, []), do: []

  def drop_c(x, [{y, n} | rest]) do
    if name_eq?(x, y), do: drop_c(x, rest), else: [{y, n} | drop_c(x, rest)]
  end

  @doc false
  def sub_n(_rho, {:lit, n}), do: {:lit, n}

  def sub_n(rho, {:var, x}) do
    case lookup_c(x, rho) do
      {:ok, n} -> {:lit, n}
      :none -> {:var, x}
    end
  end

  def sub_n(_rho, other), do: other

  @doc false
  def sub_ty(_rho, :nat), do: :nat
  def sub_ty(_rho, :bit), do: :bit
  def sub_ty(_rho, :unit), do: :unit
  def sub_ty(rho, {:pair, a, b}), do: {:pair, sub_ty(rho, a), sub_ty(rho, b)}

  def sub_ty(rho, {:rec, fields}) when is_list(fields) do
    {:rec, Enum.map(fields, fn {name, a} -> {name, sub_ty(rho, a)} end)}
  end

  def sub_ty(rho, {:vec, a, e}), do: {:vec, sub_ty(rho, a), sub_n(rho, e)}

  def sub_ty(rho, {:dat, d, as}) when is_list(as) do
    {:dat, d, Enum.map(as, &sub_ty(rho, &1))}
  end

  def sub_ty(_rho, other), do: other

  @doc """
  Substitute closed `Nat` index bindings through a protocol (`Muro.Prefix.subProto`).
  """
  def sub_proto(_rho, :end), do: :end
  def sub_proto(rho, {:send, a, s}), do: {:send, sub_ty(rho, a), sub_proto(rho, s)}
  def sub_proto(rho, {:recv, a, s}), do: {:recv, sub_ty(rho, a), sub_proto(rho, s)}

  def sub_proto(rho, {:dsend, y, a, s}) do
    {:dsend, y, sub_ty(rho, a), sub_proto(drop_c(y, rho), s)}
  end

  def sub_proto(rho, {:drecv, y, a, s}) do
    {:drecv, y, sub_ty(rho, a), sub_proto(drop_c(y, rho), s)}
  end

  def sub_proto(rho, {:esend, y, e, s}) do
    {:esend, y, sub_n(rho, e), sub_proto(rho, s)}
  end

  def sub_proto(rho, {:erecv, y, e, s}) do
    {:erecv, y, sub_n(rho, e), sub_proto(rho, s)}
  end

  def sub_proto(rho, {:isend, y, s, t}) do
    rho1 = drop_c(y, rho)
    {:isend, y, sub_proto(rho1, s), sub_proto(rho1, t)}
  end

  def sub_proto(rho, {:irecv, y, s, t}) do
    rho1 = drop_c(y, rho)
    {:irecv, y, sub_proto(rho1, s), sub_proto(rho1, t)}
  end

  def sub_proto(rho, {:choose, s, t}), do: {:choose, sub_proto(rho, s), sub_proto(rho, t)}
  def sub_proto(rho, {:branch, s, t}), do: {:branch, sub_proto(rho, s), sub_proto(rho, t)}

  def sub_proto(rho, {:case, scrut, arms}) when is_list(arms) do
    {:case, scrut, Enum.map(arms, fn {c, s} -> {c, sub_proto(rho, s)} end)}
  end

  def sub_proto(rho, {:rec, rname, body}), do: {:rec, rname, sub_proto(rho, body)}
  def sub_proto(_rho, {:svar, rname}), do: {:svar, rname}

  def sub_proto(rho, {:sjump, target, args}) when is_list(args) do
    {:sjump, target, Enum.map(args, &sub_sarg(rho, &1))}
  end

  def sub_proto(rho, {:sess, target, args}) when is_list(args) do
    {:sess, target, Enum.map(args, &sub_sarg(rho, &1))}
  end

  def sub_proto(_rho, other), do: other

  defp sub_sarg(_rho, {:lit, n}), do: {:lit, n}
  defp sub_sarg(rho, {:var, x}), do: sub_n(rho, {:var, x})
  defp sub_sarg(rho, {:suc, arg}), do: {:suc, sub_sarg(rho, arg)}

  defp sub_sarg(rho, {:call, f, args}) when is_list(args) do
    {:call, f, Enum.map(args, &sub_sarg(rho, &1))}
  end

  defp sub_sarg(_rho, other), do: other

  @doc false
  def sub_dep(x, :nat, {:nat, n}, s) when is_integer(n) and n >= 0 do
    sub_proto([{x, n}], s)
  end

  def sub_dep(_x, _ty, _val, s), do: s

  # ------------------------------------------------------------------------
  # Label extraction and immediate `pcase (byVal y)` resolution
  # (`Muro.Session.valCtor`, `Muro.Prefix.findArm`, `labelByVal`,
  # `afterLabel`, `afterNat`, `stepDep`)
  # ------------------------------------------------------------------------

  @doc false
  def val_ctor(:b0), do: {:ok, "b0"}
  def val_ctor(:b1), do: {:ok, "b1"}
  def val_ctor({:con, c, _args}), do: {:ok, name_str(c)}
  def val_ctor({:var, c}), do: {:ok, name_str(c)}
  def val_ctor(_), do: :none

  @doc false
  def find_arm(_c, []), do: :none

  def find_arm(c, [{d, s} | rest]) do
    if name_eq?(c, d), do: {:ok, s}, else: find_arm(c, rest)
  end

  @doc false
  def label_by_val(_x, :none, y, arms), do: {:case, {:name, y}, arms}

  def label_by_val(x, {:ok, c}, y, arms) do
    if name_eq?(x, y) do
      case find_arm(c, arms) do
        {:ok, t} -> t
        :none -> {:case, {:name, y}, arms}
      end
    else
      {:case, {:name, y}, arms}
    end
  end

  @doc false
  def after_label(x, mc, {:case, {:name, y}, arms}), do: label_by_val(x, mc, y, arms)
  def after_label(_x, _mc, other), do: other

  @doc false
  def after_nat(x, {:nat, n}, s) when is_integer(n) and n >= 0 do
    after_label(x, {:ok, Integer.to_string(n)}, s)
  end

  @doc false
  def step_dep(x, ty, val, s) do
    label = if ty == :nat, do: :none, else: val_ctor(val)
    after_label(x, label, sub_dep(x, ty, val, s))
  end

  # ------------------------------------------------------------------------
  # Payload inhabitation (`Muro.Session.fits`, `fitsRow`, `fitsCtors`,
  # `fitsFlds`, `inst`, `fieldOk`) and type equality (`Muro.Session.ty≟`)
  # ------------------------------------------------------------------------

  @doc false
  def ty_eq?(:nat, :nat), do: true
  def ty_eq?(:bit, :bit), do: true
  def ty_eq?(:unit, :unit), do: true
  def ty_eq?({:pair, a, b}, {:pair, c, d}), do: ty_eq?(a, c) and ty_eq?(b, d)

  def ty_eq?({:rec, fs}, {:rec, gs}) when is_list(fs) and is_list(gs) do
    length(fs) == length(gs) and
      Enum.all?(Enum.zip(fs, gs), fn {{fn1, t1}, {fn2, t2}} ->
        name_eq?(fn1, fn2) and ty_eq?(t1, t2)
      end)
  end

  def ty_eq?({:vec, a, e}, {:vec, b, f}), do: ty_eq?(a, b) and nexp_eq?(e, f)

  def ty_eq?({:dat, d1, as1}, {:dat, d2, as2}) when is_list(as1) and is_list(as2) do
    name_eq?(d1, d2) and length(as1) == length(as2) and
      Enum.all?(Enum.zip(as1, as2), fn {a, b} -> ty_eq?(a, b) end)
  end

  def ty_eq?(_, _), do: false

  defp nexp_eq?({:lit, m}, {:lit, n}), do: m == n
  defp nexp_eq?({:var, x}, {:var, y}), do: name_eq?(x, y)
  defp nexp_eq?(_, _), do: false

  @doc """
  True when closed value `val` inhabits payload type `ty` under `decls`
  (`Muro.Session.fits`).
  """
  def fits?(val, ty, decls \\ %{}) do
    fits_go?(val, ty, decls(decls))
  end

  defp fits_go?({:nat, n}, :nat, _decls) when is_integer(n) and n >= 0, do: true

  defp fits_go?({:nat, n}, {:bnat, w}, _decls)
       when is_integer(n) and is_integer(w) and n >= 0 and n <= w,
       do: true

  defp fits_go?(b, :bit, _decls) when b in [:b0, :b1], do: true
  defp fits_go?(:tt, :unit, _decls), do: true

  defp fits_go?({:tup, a, b}, {:pair, ta, tb}, decls) do
    fits_go?(a, ta, decls) and fits_go?(b, tb, decls)
  end

  defp fits_go?({:rec, vals}, {:rec, fields}, decls) when is_list(vals) and is_list(fields) do
    length(vals) == length(fields) and
      Enum.all?(Enum.zip(vals, fields), fn {{vn, val}, {fname, fty}} ->
        name_eq?(vn, fname) and fits_go?(val, fty, decls)
      end)
  end

  # Agda typed vector literal `rep v` carries the length in the move's `Ty`.
  defp fits_go?({:rep, elem}, {:vec, ety, _e}, decls) do
    fits_go?(elem, ety, decls)
  end

  # Surface vector literal `rep ix elem` carries the length expression on the value.
  defp fits_go?({:rep, ix, elem}, {:vec, ety, e}, decls) do
    nexp_of(ix) == normalize_nexp(e) and fits_go?(elem, ety, decls)
  end

  defp fits_go?({:con, cname, args}, {:dat, dname, targs}, decls)
       when is_list(args) and is_list(targs) do
    con_fits?(cname, args, dname, targs, decls)
  end

  # Surface nullary constructor parses as `{:var, atom}`.
  defp fits_go?({:var, cname}, {:dat, dname, targs}, decls) when is_list(targs) do
    con_fits?(cname, [], dname, targs, decls)
  end

  defp fits_go?(_, _, _decls), do: false

  defp con_fits?(cname, args, dname, targs, decls) do
    case fetch_decl(decls, dname) do
      {:ok, %{ctors: ctors} = decl} ->
        case fetch_ctor(ctors, cname) do
          {:ok, fields} when length(fields) == length(args) ->
            fits_flds?(decl, dname, targs, fields, args, decls)

          _ ->
            false
        end

      :none ->
        false
    end
  end

  defp fits_flds?(_decl, _dname, _targs, [], [], _decls), do: true

  defp fits_flds?(decl, dname, targs, [field | fields], [arg | args], decls) do
    case inst_field(decl, dname, targs, field, decls) do
      {:ok, expected_ty} ->
        {arg_ty_ok, val} = unwrap_spine_arg(arg, expected_ty)

        arg_ty_ok and field_ok?(field, val) and fits_go?(val, expected_ty, decls) and
          fits_flds?(decl, dname, targs, fields, args, decls)

      :none ->
        false
    end
  end

  defp fits_flds?(_decl, _dname, _targs, _fields, _args, _decls), do: false

  defp unwrap_spine_arg({:typed, arg_ty, val}, expected_ty) do
    {ty_eq?(arg_ty, expected_ty), val}
  end

  defp unwrap_spine_arg(val, _expected_ty), do: {true, val}

  defp field_ok?({:bnat, w}, {:nat, n}) when is_integer(w) and is_integer(n) and n >= 0 do
    n <= w
  end

  defp field_ok?({:bnat, _w}, _val), do: false
  defp field_ok?(_field, _val), do: true

  defp inst_field(_decl, _dname, _targs, :nat, _decls), do: {:ok, :nat}
  defp inst_field(_decl, _dname, _targs, {:bnat, _w}, _decls), do: {:ok, :nat}
  defp inst_field(_decl, _dname, _targs, :bit, _decls), do: {:ok, :bit}
  defp inst_field(_decl, _dname, _targs, :unit, _decls), do: {:ok, :unit}

  defp inst_field(_decl, _dname, targs, {:par, i}, _decls) when is_integer(i) and i >= 0 do
    if i < length(targs), do: {:ok, Enum.at(targs, i)}, else: :none
  end

  defp inst_field(decl, dname, targs, {:pair, a, b}, decls) do
    with {:ok, ta} <- inst_field(decl, dname, targs, a, decls),
         {:ok, tb} <- inst_field(decl, dname, targs, b, decls) do
      {:ok, {:pair, ta, tb}}
    end
  end

  defp inst_field(decl, dname, targs, {:self, fs}, decls) when is_list(fs) do
    with {:ok, ts} <- inst_all(decl, dname, targs, fs, decls),
         true <- length(ts) == decl.np do
      {:ok, {:dat, dname, ts}}
    else
      _ -> :none
    end
  end

  defp inst_field(decl, dname, targs, {:dat, ename, fs}, decls) when is_list(fs) do
    with {:ok, ts} <- inst_all(decl, dname, targs, fs, decls),
         {:ok, %{np: np}} <- fetch_decl(decls, ename),
         true <- length(ts) == np do
      {:ok, {:dat, ename, ts}}
    else
      _ -> :none
    end
  end

  defp inst_field(_decl, _dname, _targs, _other, _decls), do: :none

  defp inst_all(_decl, _dname, _targs, [], _decls), do: {:ok, []}

  defp inst_all(decl, dname, targs, [f | fs], decls) do
    with {:ok, a} <- inst_field(decl, dname, targs, f, decls),
         {:ok, rest} <- inst_all(decl, dname, targs, fs, decls) do
      {:ok, [a | rest]}
    end
  end

  defp fetch_decl(decls, name) do
    key = name_str(name)

    case Map.fetch(decls, key) do
      {:ok, decl} -> {:ok, decl}
      :error -> :none
    end
  end

  defp fetch_ctor(ctors, name) when is_map(ctors) do
    key = name_str(name)

    case Map.fetch(ctors, key) do
      {:ok, fields} -> {:ok, fields}
      :error -> :none
    end
  end

  defp fetch_ctor(ctors, name) when is_list(ctors) do
    case Enum.find(ctors, fn {c, _fields} -> name_eq?(c, name) end) do
      {_c, fields} -> {:ok, fields}
      nil -> :none
    end
  end

  defp nexp_of({:nat, n}) when is_integer(n) and n >= 0, do: {:lit, n}
  defp nexp_of({:var, name}), do: {:var, name_str(name)}
  defp nexp_of(_), do: :invalid

  defp normalize_nexp({:lit, n}), do: {:lit, n}
  defp normalize_nexp({:var, name}), do: {:var, name_str(name)}
  defp normalize_nexp(other), do: other

  # ------------------------------------------------------------------------
  # Finite Brzozowski derivative (`Muro.Deriv.δ`, `δ*`, `accept`, `positions`)
  # ------------------------------------------------------------------------

  defp keep(true, s), do: {:ok, s}
  defp keep(false, _s), do: :none

  defp pick(:b0, s, _t), do: {:ok, s}
  defp pick(:b1, _s, t), do: {:ok, t}
  defp pick(_, _s, _t), do: :none

  defp ty_match?(:any, _expected), do: true
  defp ty_match?(actual, expected), do: ty_eq?(actual, expected)

  @doc """
  One-step Brzozowski derivative of a finite protocol (`Muro.Deriv.δ`).

  Returns `{:ok, residual}` when `move` is legal at `proto`, or `:none`.
  """
  def delta(move, proto, decls \\ %{}) do
    delta_go(normalize_move(move), proto, decls(decls))
  end

  defp delta_go({:say, :send, a, v}, {:send, b, s}, decls) do
    if ty_match?(a, b), do: keep(fits_go?(v, b, decls), s), else: :none
  end

  defp delta_go({:say, :recv, a, v}, {:recv, b, s}, decls) do
    if ty_match?(a, b), do: keep(fits_go?(v, b, decls), s), else: :none
  end

  defp delta_go({:sel, :send, b}, {:choose, s, t}, _decls), do: pick(b, s, t)
  defp delta_go({:sel, :recv, b}, {:branch, s, t}, _decls), do: pick(b, s, t)

  defp delta_go({:say, :send, a, v}, {:dsend, x, b, s}, decls) do
    if ty_match?(a, b) do
      if fits_go?(v, b, decls), do: {:ok, step_dep(x, b, v, s)}, else: :none
    else
      :none
    end
  end

  defp delta_go({:say, :recv, a, v}, {:drecv, x, b, s}, decls) do
    if ty_match?(a, b) do
      if fits_go?(v, b, decls), do: {:ok, step_dep(x, b, v, s)}, else: :none
    else
      :none
    end
  end

  defp delta_go({:say, :send, a, {:nat, n} = v}, {:esend, x, {:lit, w}, s}, _decls)
       when is_integer(n) and n >= 0 and is_integer(w) and w >= 0 do
    if ty_match?(a, :nat) and n <= w, do: {:ok, after_nat(x, v, s)}, else: :none
  end

  defp delta_go({:say, :recv, a, {:nat, n} = v}, {:erecv, x, {:lit, w}, s}, _decls)
       when is_integer(n) and n >= 0 and is_integer(w) and w >= 0 do
    if ty_match?(a, :nat) and n <= w, do: {:ok, after_nat(x, v, s)}, else: :none
  end

  defp delta_go({:say, :send, a, v}, {:isend, _x, s, t}, _decls) do
    if ty_match?(a, :bit), do: pick(v, s, t), else: :none
  end

  defp delta_go({:say, :recv, a, v}, {:irecv, _x, s, t}, _decls) do
    if ty_match?(a, :bit), do: pick(v, s, t), else: :none
  end

  defp delta_go(_move, _proto, _decls), do: :none

  @doc """
  Word derivative of a finite protocol (`Muro.Deriv.δ*`).
  """
  def delta_star(moves, proto, decls \\ %{}) when is_list(moves) do
    delta_star_go(moves, proto, decls(decls))
  end

  defp delta_star_go([], proto, _decls), do: {:ok, proto}

  defp delta_star_go([m | ms], proto, decls) do
    case delta_go(normalize_move(m), proto, decls) do
      {:ok, next} -> delta_star_go(ms, next, decls)
      :none -> :none
    end
  end

  @doc """
  Decide prefix acceptance for a finite protocol via `delta_star/3`
  (`Muro.Prefix.accept` / `Muro.Deriv.accept-δ*`).
  """
  def accept?(moves, proto, decls \\ %{}) when is_list(moves) do
    match?({:ok, _}, delta_star(moves, proto, decls))
  end

  @doc """
  Syntactic size of a finite protocol (`Muro.Deriv.size`).
  """
  def size(:end), do: 1
  def size({:send, _, s}), do: 1 + size(s)
  def size({:recv, _, s}), do: 1 + size(s)
  def size({:dsend, _, _, s}), do: 1 + size(s)
  def size({:drecv, _, _, s}), do: 1 + size(s)
  def size({:esend, _, _, s}), do: 1 + size(s)
  def size({:erecv, _, _, s}), do: 1 + size(s)
  def size({:isend, _, s, t}), do: 1 + size(s) + size(t)
  def size({:irecv, _, s, t}), do: 1 + size(s) + size(t)
  def size({:choose, s, t}), do: 1 + size(s) + size(t)
  def size({:branch, s, t}), do: 1 + size(s) + size(t)

  def size({:case, _, arms}) when is_list(arms) do
    1 + Enum.reduce(arms, 0, fn {_c, s}, acc -> acc + size(s) end)
  end

  @doc """
  Syntactic positions of a finite protocol (`Muro.Deriv.positions`).
  """
  def positions(s), do: [s | below_positions(s)]

  defp below_positions(:end), do: []
  defp below_positions({:send, _, s}), do: positions(s)
  defp below_positions({:recv, _, s}), do: positions(s)
  defp below_positions({:dsend, _, _, s}), do: positions(s)
  defp below_positions({:drecv, _, _, s}), do: positions(s)
  defp below_positions({:esend, _, _, s}), do: positions(s)
  defp below_positions({:erecv, _, _, s}), do: positions(s)
  defp below_positions({:isend, _, s, t}), do: positions(s) ++ positions(t)
  defp below_positions({:irecv, _, s, t}), do: positions(s) ++ positions(t)
  defp below_positions({:choose, s, t}), do: positions(s) ++ positions(t)
  defp below_positions({:branch, s, t}), do: positions(s) ++ positions(t)

  defp below_positions({:case, _, arms}) when is_list(arms) do
    Enum.flat_map(arms, fn {_c, s} -> positions(s) end)
  end

  # ------------------------------------------------------------------------
  # Guarded recursive elaboration (`Muro.Rec.elabC`, `elabNest`, `elabArms`)
  # and finite node-table compilation (`Muro.DerivRec.compileC`, `fill`,
  # `load`, `loadS`, `δ`, `δ*`, `accept`, `closure`, `dualTable`)
  # ------------------------------------------------------------------------

  @doc """
  Elaborate finite recursive syntax `SExp` to guarded syntax `CExp`
  (`Muro.Rec.elabC`).
  """
  def elab_c(_gamma, :end), do: {:good, {:c_emb, :g_end}}

  def elab_c(gamma, {:send, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_send, a, c}}}
  end

  def elab_c(gamma, {:recv, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_recv, a, c}}}
  end

  def elab_c(gamma, {:dsend, x, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_dsend, x, a, c}}}
  end

  def elab_c(gamma, {:drecv, x, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_drecv, x, a, c}}}
  end

  def elab_c(gamma, {:esend, x, e, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_esend, x, e, c}}}
  end

  def elab_c(gamma, {:erecv, x, e, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_emb, {:g_erecv, x, e, c}}}
  end

  def elab_c(gamma, {:isend, x, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_emb, {:g_isend, x, c, d}}}
    end
  end

  def elab_c(gamma, {:irecv, x, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_emb, {:g_irecv, x, c, d}}}
    end
  end

  def elab_c(gamma, {:choose, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_emb, {:g_choose, c, d}}}
    end
  end

  def elab_c(gamma, {:branch, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_emb, {:g_branch, c, d}}}
    end
  end

  def elab_c(gamma, {:case, scrut, arms}) when is_list(arms) do
    with {:good, es} <- elab_arms(gamma, arms) do
      {:good, {:c_emb, {:g_case, scrut, es}}}
    end
  end

  def elab_c(gamma, {:svar, x}), do: elab_var(gamma, x)
  def elab_c(gamma, {:rec, x, s}), do: elab_nest([x], [{x, :ung} | gamma], s)

  defp elab_nest(xs, gamma, {:rec, y, s}), do: elab_nest([y | xs], [{y, :ung} | gamma], s)
  defp elab_nest(_xs, gamma, {:svar, x}), do: elab_var(gamma, x)
  defp elab_nest(_xs, _gamma, :end), do: {:good, {:c_emb, :g_end}}

  defp elab_nest(xs, gamma, {:send, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_send, a, c}}}
  end

  defp elab_nest(xs, gamma, {:recv, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_recv, a, c}}}
  end

  defp elab_nest(xs, gamma, {:dsend, x, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_dsend, x, a, c}}}
  end

  defp elab_nest(xs, gamma, {:drecv, x, a, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_drecv, x, a, c}}}
  end

  defp elab_nest(xs, gamma, {:esend, x, e, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_esend, x, e, c}}}
  end

  defp elab_nest(xs, gamma, {:erecv, x, e, s}) do
    with {:good, c} <- elab_c(guard_sctx(gamma), s), do: {:good, {:c_mu, xs, {:g_erecv, x, e, c}}}
  end

  defp elab_nest(xs, gamma, {:isend, x, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_mu, xs, {:g_isend, x, c, d}}}
    end
  end

  defp elab_nest(xs, gamma, {:irecv, x, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_mu, xs, {:g_irecv, x, c, d}}}
    end
  end

  defp elab_nest(xs, gamma, {:choose, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_mu, xs, {:g_choose, c, d}}}
    end
  end

  defp elab_nest(xs, gamma, {:branch, s, t}) do
    g = guard_sctx(gamma)

    with {:good, c} <- elab_c(g, s),
         {:good, d} <- elab_c(g, t) do
      {:good, {:c_mu, xs, {:g_branch, c, d}}}
    end
  end

  defp elab_nest(xs, gamma, {:case, scrut, arms}) when is_list(arms) do
    with {:good, es} <- elab_arms(gamma, arms) do
      {:good, {:c_mu, xs, {:g_case, scrut, es}}}
    end
  end

  defp elab_arms(_gamma, []), do: {:good, []}

  defp elab_arms(gamma, [{c, s} | rest]) do
    with {:good, e} <- elab_c(gamma, s),
         {:good, es} <- elab_arms(gamma, rest) do
      {:good, [{c, e} | es]}
    end
  end

  defp elab_var(gamma, x) do
    case find_sctx(x, gamma) do
      :none -> {:bad_free, x}
      {:ok, :ung} -> :bad_unguarded
      {:ok, :gua} -> {:good, {:c_var, x}}
    end
  end

  defp guard_sctx([]), do: []
  defp guard_sctx([{x, _} | rest]), do: [{x, :gua} | guard_sctx(rest)]

  defp find_sctx(_x, []), do: :none

  defp find_sctx(x, [{y, stat} | rest]) do
    if name_eq?(x, y), do: {:ok, stat}, else: find_sctx(x, rest)
  end

  @doc """
  Compile guarded recursive syntax `CExp` into a finite slot table
  (`Muro.DerivRec.compileC`).
  """
  def compile_c(ids, {:c_var, x}, table) do
    case lookup_id(x, ids) do
      {:ok, i} -> {:ok, {table, i}}
      :none -> :none
    end
  end

  def compile_c(ids, {:c_emb, g}, table) do
    idx = length(table)

    case fill(ids, g, reserve(table)) do
      {:ok, {t1, slot}} -> {:ok, {set_slot(idx, slot, t1), idx}}
      :none -> :none
    end
  end

  def compile_c(ids, {:c_mu, xs, g}, table) do
    idx = length(table)

    case fill(bind_ids(xs, idx, ids), g, reserve(table)) do
      {:ok, {t1, slot}} -> {:ok, {set_slot(idx, slot, t1), idx}}
      :none -> :none
    end
  end

  defp fill(_ids, :g_end, table), do: {:ok, {table, :s_end}}

  defp fill(ids, {:g_send, a, c}, table) do
    case compile_c(ids, c, table) do
      {:ok, {t1, j}} -> {:ok, {t1, {:s_send, a, j}}}
      :none -> :none
    end
  end

  defp fill(ids, {:g_recv, a, c}, table) do
    case compile_c(ids, c, table) do
      {:ok, {t1, j}} -> {:ok, {t1, {:s_recv, a, j}}}
      :none -> :none
    end
  end

  defp fill(ids, {:g_choose, c, d}, table) do
    with {:ok, {t1, j}} <- compile_c(ids, c, table),
         {:ok, {t2, k}} <- compile_c(ids, d, t1) do
      {:ok, {t2, {:s_choose, j, k}}}
    end
  end

  defp fill(ids, {:g_branch, c, d}, table) do
    with {:ok, {t1, j}} <- compile_c(ids, c, table),
         {:ok, {t2, k}} <- compile_c(ids, d, t1) do
      {:ok, {t2, {:s_branch, j, k}}}
    end
  end

  defp fill(_ids, {:g_dsend, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_drecv, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_esend, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_erecv, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_isend, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_irecv, _, _, _}, table), do: {:ok, {table, :s_inert}}
  defp fill(_ids, {:g_case, _, _}, table), do: {:ok, {table, :s_inert}}

  defp lookup_id(_x, []), do: :none

  defp lookup_id(x, [{y, i} | rest]) do
    if name_eq?(x, y), do: {:ok, i}, else: lookup_id(x, rest)
  end

  defp bind_ids([], _i, ids), do: ids
  defp bind_ids([x | xs], i, ids), do: [{x, i} | bind_ids(xs, i, ids)]

  defp reserve(table), do: table ++ [:s_inert]

  defp set_slot(0, slot, []), do: [slot]
  defp set_slot(0, slot, [_ | rest]), do: [slot | rest]
  defp set_slot(_i, _slot, []), do: []
  defp set_slot(i, slot, [x | rest]) when i > 0, do: [x | set_slot(i - 1, slot, rest)]

  @doc """
  Compile a closed guarded `CExp` into `{:ok, {table, entry}}` (`Muro.DerivRec.load`).
  """
  def load(cexp), do: compile_c([], cexp, [])

  @doc """
  Elaborate and compile a closed `SExp` into `{:ok, {table, entry}}` (`Muro.DerivRec.loadS`).
  """
  def load_s(sexp) do
    case elab_c([], sexp) do
      {:good, cexp} -> load(cexp)
      {:bad_free, _} -> :none
      :bad_unguarded -> :none
    end
  end

  @doc """
  Lookup a slot in a compiled recursive table (`Muro.DerivRec.lookup`).
  """
  def lookup_slot(table, i) when is_list(table) and is_integer(i) and i >= 0 do
    case Enum.fetch(table, i) do
      {:ok, slot} -> {:ok, slot}
      :error -> :none
    end
  end

  def lookup_slot(_table, _i), do: :none

  @doc """
  Check that node index `j` lies inside `table` (`Muro.DerivRec.land`).
  """
  def land(table, j) when is_list(table) and is_integer(j) and j >= 0 do
    if j < length(table), do: {:ok, j}, else: :none
  end

  def land(_table, _j), do: :none

  @doc """
  Finite closure of a compiled recursive table (`Muro.DerivRec.closure`).
  """
  def closure_rec(table) when is_list(table), do: below_nat(length(table))

  defp below_nat(0), do: []
  defp below_nat(n) when n > 0, do: [n - 1 | below_nat(n - 1)]

  @doc """
  One-step derivative on a compiled recursive table (`Muro.DerivRec.δ`).
  """
  def delta_rec(table, move, i, decls \\ %{}) when is_list(table) do
    case lookup_slot(table, i) do
      {:ok, slot} -> step_slot(table, normalize_move(move), slot, decls(decls))
      :none -> :none
    end
  end

  defp step_slot(table, {:say, :send, a, v}, {:s_send, b, j}, decls) do
    if ty_match?(a, b) and fits_go?(v, b, decls), do: land(table, j), else: :none
  end

  defp step_slot(table, {:say, :recv, a, v}, {:s_recv, b, j}, decls) do
    if ty_match?(a, b) and fits_go?(v, b, decls), do: land(table, j), else: :none
  end

  defp step_slot(table, {:sel, :send, :b0}, {:s_choose, j, _k}, _decls), do: land(table, j)
  defp step_slot(table, {:sel, :send, :b1}, {:s_choose, _j, k}, _decls), do: land(table, k)
  defp step_slot(table, {:sel, :recv, :b0}, {:s_branch, j, _k}, _decls), do: land(table, j)
  defp step_slot(table, {:sel, :recv, :b1}, {:s_branch, _j, k}, _decls), do: land(table, k)
  defp step_slot(_table, _move, _slot, _decls), do: :none

  @doc """
  Word derivative on a compiled recursive table (`Muro.DerivRec.δ*`).
  """
  def delta_rec_star(table, moves, i, decls \\ %{}) when is_list(table) and is_list(moves) do
    delta_rec_star_go(table, moves, i, decls(decls))
  end

  defp delta_rec_star_go(table, [], i, _decls), do: land(table, i)

  defp delta_rec_star_go(table, [m | ms], i, decls) do
    case delta_rec(table, m, i, decls) do
      {:ok, j} -> delta_rec_star_go(table, ms, j, decls)
      :none -> :none
    end
  end

  @doc """
  Decide prefix acceptance on a compiled recursive table (`Muro.DerivRec.accept`).
  """
  def accept_rec?(table, moves, i, decls \\ %{}) when is_list(table) and is_list(moves) do
    match?({:ok, _}, delta_rec_star(table, moves, i, decls))
  end

  @doc """
  Dual of one table slot (`Muro.DerivRec.dualSlot`).
  """
  def dual_slot(:s_end), do: :s_end
  def dual_slot({:s_send, a, j}), do: {:s_recv, a, j}
  def dual_slot({:s_recv, a, j}), do: {:s_send, a, j}
  def dual_slot({:s_choose, j, k}), do: {:s_branch, j, k}
  def dual_slot({:s_branch, j, k}), do: {:s_choose, j, k}
  def dual_slot(:s_inert), do: :s_inert

  @doc """
  Dual of a compiled table (`Muro.DerivRec.dualTable`).
  """
  def dual_table(table) when is_list(table), do: Enum.map(table, &dual_slot/1)

  # ------------------------------------------------------------------------
  # Extended lexical derivative for surface protocols outside the two
  # Agda fragments (named continuations, numeric positions, and guarded rec
  # combined with dependent, evidence, indexed, or `case` heads).
  #
  # Uses `Muro.Rec`-style lexical mu-frame restoration (`restore_frame/2`)
  # and delegates every exposed action head to `delta/3`.
  # ------------------------------------------------------------------------

  @doc false
  def expose_ext(proto, frames, fallback_recs, seen, opener, fuel)

  def expose_ext(_proto, _frames, _fallback_recs, _seen, _opener, n) when n <= 0 do
    {:error, "out of fuel"}
  end

  def expose_ext({:rec, _, _} = proto, frames, fallback_recs, seen, opener, n) do
    {names, inner} = collect_recs(proto, [])

    if Enum.any?(names, &({:rec, &1} in seen)) do
      {:error, "unguarded rec"}
    else
      seen1 = Enum.map(names, &{:rec, &1}) ++ seen

      case inner do
        :end ->
          {:ok, :end, frames}

        {:svar, x} ->
          if Enum.any?(names, &name_eq?(&1, x)) do
            {:error, "unguarded rec"}
          else
            expose_ext(inner, frames, fallback_recs, seen1, opener, n - 1)
          end

        {:sjump, target, args} ->
          expose_jump(target, args, seen1, opener, n - 1)

        {:sess, target, args} ->
          expose_jump(target, args, seen1, opener, n - 1)

        head ->
          {:ok, head, [{names, head} | frames]}
      end
    end
  end

  def expose_ext({:svar, name}, frames, fallback_recs, seen, opener, n) do
    mark = {:svar, name}

    if mark in seen do
      {:error, "unguarded rec"}
    else
      case restore_frame(name, frames) do
        {:ok, restored, body} ->
          expose_ext(body, restored, fallback_recs, [mark | seen], opener, n - 1)

        :none ->
          case Map.get(fallback_recs, name) do
            nil ->
              {:error, "unknown continuation #{name}"}

            body ->
              expose_ext(body, [], fallback_recs, [mark | seen], opener, n - 1)
          end
      end
    end
  end

  def expose_ext({:sjump, target, args}, _frames, _fallback_recs, seen, opener, n) do
    expose_jump(target, args, seen, opener, n)
  end

  def expose_ext({:sess, target, args}, _frames, _fallback_recs, seen, opener, n) do
    expose_jump(target, args, seen, opener, n)
  end

  def expose_ext(head, frames, _fallback_recs, _seen, _opener, _n) do
    {:ok, head, frames}
  end

  defp expose_jump(target, args, seen, opener, n) do
    mark = {:jump, target, args}

    if mark in seen do
      {:error, "unguarded rec"}
    else
      case opener.(target, args) do
        {:ok, proto} -> expose_ext(proto, [], %{}, [mark | seen], opener, n - 1)
        {:error, _} = err -> err
      end
    end
  end

  defp collect_recs({:rec, name, body}, names), do: collect_recs(body, [name | names])
  defp collect_recs(other, names), do: {names, other}

  defp restore_frame(_x, []), do: :none

  defp restore_frame(x, [{names, body} = frame | rest]) do
    if Enum.any?(names, &name_eq?(x, &1)) do
      {:ok, [frame | rest], body}
    else
      restore_frame(x, rest)
    end
  end

  @doc false
  def delta_ext(move, head, frames, decls) do
    case delta(move, head, decls) do
      {:ok, next} -> {:ok, next, frames}
      :none -> :none
    end
  end

  # ------------------------------------------------------------------------
  # Name helpers
  # ------------------------------------------------------------------------

  defp name_str(name) when is_binary(name), do: name
  defp name_str(name) when is_atom(name), do: Atom.to_string(name)
  defp name_str(other), do: to_string(other)

  defp name_eq?(a, b), do: name_str(a) == name_str(b)
end
