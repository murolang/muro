defmodule Muro.Emit.Haskell.Session do
  @moduledoc false

  # A session is a promoted `Muro__S` index on a phantom `Muro__Chan`.
  # The operations (`muro__send`, `muro__recv`, `muro__pick0`,
  # `muro__pick1`, `muro__offer`) are the only way to change that index,
  # so a send on a receive, a receive of the wrong payload, or a label
  # that is not one of the two branches is rejected by GHC.
  #
  # The channel is a phantom newtype, not a GADT. The index never appears
  # in a value, and a GADT would not make the operations safer. `Safe`
  # stays on. `UndecidableInstances` is added only when a recursive
  # session needs one dual unfold step of the form
  # `DualStep (Unfold n)`, which is one guarded step and terminates.
  #
  # A recursive session is `Muro__Fix` plus a closed family `Muro__Unfold`
  # that exposes one action. `muro__unfold` changes the index and does
  # not build an infinite type. The host drives two `IORef` queues.

  @pick0 "pick0"
  @pick1 "pick1"
  @b0 "b0"
  @b1 "b1"

  @doc false
  def plan(decls) when is_list(decls) do
    by = Map.new(decls, &{&1.name, &1})

    with :ok <- each(decls, &check_decl(&1, by)),
         :ok <- cycles(decls, by) do
      {:ok, %{decls: decls, by: by, recs: recs(decls)}}
    end
  end

  @doc false
  def render(plan, pay) when is_function(pay, 1) do
    syn = Map.new(plan.decls, &{&1.name, synonym(&1.name)})

    with :ok <- each(plan.decls, &check_payloads(&1, pay)) do
      {lines, u_eqs, d_eqs, n} =
        Enum.reduce(order(plan.decls), {[], [], [], 0}, fn decl, {lines, u_eqs, d_eqs, n} ->
          {line, u_eqs, d_eqs, n} = one_type(decl, syn, pay, u_eqs, d_eqs, n)
          {lines ++ [line], u_eqs, d_eqs, n}
        end)

      fam = families(u_eqs, d_eqs)
      types = Enum.join(lines, "\n")
      opens = Enum.map_join(plan.decls, "\n", &opener(&1, syn))
      pre = runtime(fam) <> "\n" <> types <> "\n" <> opens <> "\n"

      {:ok,
       %{
         pre: pre,
         exports: exports(plan.decls, syn),
         undecidable: n > 0
       }}
    end
  end

  defp one_type(decl, syn, pay, u_eqs, d_eqs, n) do
    name = Map.fetch!(syn, decl.name)

    case decl.proto do
      {:dual, target} when is_binary(target) ->
        {"type #{name} = Muro__Dual #{Map.fetch!(syn, target)}", u_eqs, d_eqs, n}

      proto ->
        {rhs, u_eqs, d_eqs, n} = ty(proto, %{}, syn, pay, u_eqs, d_eqs, n)
        {"type #{name} = #{rhs}", u_eqs, d_eqs, n}
    end
  end

  defp check_decl(decl, by) do
    cond do
      decl.params != [] ->
        {:error, decl, "parameter"}

      true ->
        case decl.proto do
          {:dual, ref} -> check_dual(decl, ref, by)
          {:seen, _, _, _} -> {:error, decl, "seen"}
          proto -> check_proto(proto, decl, by, MapSet.new())
        end
    end
  end

  defp check_dual(decl, name, by) when is_binary(name) do
    if Map.has_key?(by, name), do: :ok, else: {:error, decl, "unknown"}
  end

  defp check_dual(decl, {:sess, _, _}, _by), do: {:error, decl, "argument"}
  defp check_dual(decl, _, _), do: {:error, decl, "unknown"}

  defp check_proto(:end, _decl, _by, _bound), do: :ok

  defp check_proto({:send, ty, s}, decl, by, bound) do
    with :ok <- check_pay(ty, decl), do: check_proto(s, decl, by, bound)
  end

  defp check_proto({:recv, ty, s}, decl, by, bound) do
    with :ok <- check_pay(ty, decl), do: check_proto(s, decl, by, bound)
  end

  defp check_proto({:choose, a, b}, decl, by, bound) do
    with :ok <- check_proto(a, decl, by, bound), do: check_proto(b, decl, by, bound)
  end

  defp check_proto({:branch, a, b}, decl, by, bound) do
    with :ok <- check_proto(a, decl, by, bound), do: check_proto(b, decl, by, bound)
  end

  defp check_proto({:isend, _, a, b}, decl, by, bound) do
    with :ok <- check_proto(a, decl, by, bound), do: check_proto(b, decl, by, bound)
  end

  defp check_proto({:irecv, _, a, b}, decl, by, bound) do
    with :ok <- check_proto(a, decl, by, bound), do: check_proto(b, decl, by, bound)
  end

  defp check_proto({:rec, x, s}, decl, by, bound) do
    if guarded?(s, x, false) do
      check_proto(s, decl, by, MapSet.put(bound, x))
    else
      {:error, decl, "unguarded"}
    end
  end

  defp check_proto({:svar, x}, decl, _by, bound) do
    if MapSet.member?(bound, x), do: :ok, else: {:error, decl, "unknown"}
  end

  defp check_proto({:sess, name, []}, decl, by, _bound) do
    if Map.has_key?(by, name), do: :ok, else: {:error, decl, "unknown"}
  end

  defp check_proto({:sess, _, _}, decl, _by, _bound), do: {:error, decl, "argument"}
  defp check_proto({:dsend, _, _, _}, decl, _, _), do: {:error, decl, "dependent"}
  defp check_proto({:drecv, _, _, _}, decl, _, _), do: {:error, decl, "dependent"}
  defp check_proto({:esend, _, _, _}, decl, _, _), do: {:error, decl, "evidence"}
  defp check_proto({:erecv, _, _, _}, decl, _, _), do: {:error, decl, "evidence"}
  defp check_proto({:case, _, _}, decl, _, _), do: {:error, decl, "case"}
  defp check_proto({:seen, _, _, _}, decl, _, _), do: {:error, decl, "seen"}
  defp check_proto(_, decl, _, _), do: {:error, decl, "unknown"}

  defp check_pay(:nat, _decl), do: :ok
  defp check_pay(:bit, _decl), do: :ok
  defp check_pay(:unit, _decl), do: :ok

  defp check_pay({:pair, a, b}, decl) do
    with :ok <- check_pay(a, decl), do: check_pay(b, decl)
  end

  defp check_pay({:dat, _name, args}, decl) do
    each(args, &check_pay(&1, decl))
  end

  defp check_pay(_, decl), do: {:error, decl, "payload"}

  defp check_payloads(decl, pay) do
    case decl.proto do
      {:dual, _} -> :ok
      proto -> pay_walk(proto, decl, pay)
    end
  end

  defp pay_walk(:end, _decl, _pay), do: :ok

  defp pay_walk({:send, ty, s}, decl, pay) do
    with :ok <- pay_one(ty, decl, pay), do: pay_walk(s, decl, pay)
  end

  defp pay_walk({:recv, ty, s}, decl, pay) do
    with :ok <- pay_one(ty, decl, pay), do: pay_walk(s, decl, pay)
  end

  defp pay_walk({:choose, a, b}, decl, pay) do
    with :ok <- pay_walk(a, decl, pay), do: pay_walk(b, decl, pay)
  end

  defp pay_walk({:branch, a, b}, decl, pay) do
    with :ok <- pay_walk(a, decl, pay), do: pay_walk(b, decl, pay)
  end

  defp pay_walk({:isend, _, a, b}, decl, pay) do
    with :ok <- pay_walk(a, decl, pay), do: pay_walk(b, decl, pay)
  end

  defp pay_walk({:irecv, _, a, b}, decl, pay) do
    with :ok <- pay_walk(a, decl, pay), do: pay_walk(b, decl, pay)
  end

  defp pay_walk({:rec, _, s}, decl, pay), do: pay_walk(s, decl, pay)
  defp pay_walk({:svar, _}, _decl, _pay), do: :ok
  defp pay_walk({:sess, _, []}, _decl, _pay), do: :ok
  defp pay_walk(_, decl, _pay), do: {:error, decl, "unknown"}

  defp pay_one(ty, decl, pay) do
    case pay.(ty) do
      {:ok, _} -> :ok
      {:error, reason} -> {:error, decl, reason}
    end
  end

  # An action (send, receive, choice, bit choice) guards every later use
  # of this variable. `rec X. X` is not a protocol.
  defp guarded?(:end, _x, _on), do: true
  defp guarded?({:svar, y}, x, on) when y == x, do: on
  defp guarded?({:svar, _}, _x, _on), do: true
  defp guarded?({:send, _, s}, x, _), do: guarded?(s, x, true)
  defp guarded?({:recv, _, s}, x, _), do: guarded?(s, x, true)
  defp guarded?({:choose, a, b}, x, _), do: guarded?(a, x, true) and guarded?(b, x, true)
  defp guarded?({:branch, a, b}, x, _), do: guarded?(a, x, true) and guarded?(b, x, true)
  defp guarded?({:isend, _, a, b}, x, _), do: guarded?(a, x, true) and guarded?(b, x, true)
  defp guarded?({:irecv, _, a, b}, x, _), do: guarded?(a, x, true) and guarded?(b, x, true)

  defp guarded?({:rec, y, s}, x, on) do
    guarded?(s, x, on) and guarded?(s, y, false)
  end

  defp guarded?({:sess, _, _}, _x, _on), do: true
  defp guarded?(_, _x, _on), do: false

  defp cycles(decls, by) do
    graph = Map.new(decls, fn d -> {d.name, edges(d.proto, by)} end)

    case Enum.find(decls, &cycle?(graph, &1.name, MapSet.new())) do
      nil -> :ok
      decl -> {:error, decl, "cycle"}
    end
  end

  defp edges({:dual, name}, _by) when is_binary(name), do: [name]
  defp edges(proto, _by), do: jumps(proto)

  defp jumps(:end), do: []
  defp jumps({:send, _, s}), do: jumps(s)
  defp jumps({:recv, _, s}), do: jumps(s)
  defp jumps({:choose, a, b}), do: jumps(a) ++ jumps(b)
  defp jumps({:branch, a, b}), do: jumps(a) ++ jumps(b)
  defp jumps({:isend, _, a, b}), do: jumps(a) ++ jumps(b)
  defp jumps({:irecv, _, a, b}), do: jumps(a) ++ jumps(b)
  defp jumps({:rec, _, s}), do: jumps(s)
  defp jumps({:svar, _}), do: []
  defp jumps({:sess, name, []}), do: [name]
  defp jumps(_), do: []

  defp cycle?(graph, name, seen) do
    if MapSet.member?(seen, name) do
      true
    else
      seen = MapSet.put(seen, name)
      Enum.any?(Map.get(graph, name, []), &cycle?(graph, &1, seen))
    end
  end

  # A jump to a session already on the path is a cycle. A session that
  # only points at later sessions is not, so this is a reachability of
  # a node back to itself, including a self-jump.
  # `cycle?/3` above treats a node as seen before its children, so a
  # self-jump and a mutual jump are both cycles. An acyclic chain
  # visits each name once and returns false. Good.

  defp recs(decls) do
    Enum.flat_map(decls, fn d ->
      case d.proto do
        {:dual, _} -> []
        proto -> rec_vars(proto)
      end
    end)
  end

  defp rec_vars(:end), do: []
  defp rec_vars({:send, _, s}), do: rec_vars(s)
  defp rec_vars({:recv, _, s}), do: rec_vars(s)
  defp rec_vars({:choose, a, b}), do: rec_vars(a) ++ rec_vars(b)
  defp rec_vars({:branch, a, b}), do: rec_vars(a) ++ rec_vars(b)
  defp rec_vars({:isend, _, a, b}), do: rec_vars(a) ++ rec_vars(b)
  defp rec_vars({:irecv, _, a, b}), do: rec_vars(a) ++ rec_vars(b)
  defp rec_vars({:rec, x, s}), do: [x | rec_vars(s)]
  defp rec_vars({:svar, _}), do: []
  defp rec_vars({:sess, _, _}), do: []
  defp rec_vars(_), do: []

  # Declaration order, dependencies first. A dual and a nullary jump
  # name the other synonym. Recursion is a `Muro__Fix`, not a synonym
  # cycle, and is not an edge here.
  defp order(decls) do
    graph = Map.new(decls, fn d -> {d.name, dep_names(d.proto)} end)
    names = Enum.map(decls, & &1.name)
    {acc, _} = topo(names, graph, MapSet.new(), [])
    Enum.map(acc, fn name -> Enum.find(decls, &(&1.name == name)) end)
  end

  defp dep_names({:dual, name}) when is_binary(name), do: [name]
  defp dep_names(proto), do: jumps(proto)

  defp topo([], _graph, seen, acc), do: {acc, seen}

  defp topo([name | rest], graph, seen, acc) do
    if MapSet.member?(seen, name) do
      topo(rest, graph, seen, acc)
    else
      {deps, seen} = topo(Map.get(graph, name, []), graph, MapSet.put(seen, name), [])
      topo(rest, graph, seen, acc ++ deps ++ [name])
    end
  end

  # Scope is the innermost symbol of each recursion variable. Each `rec`
  # takes a fresh symbol, and the unfold equation is that body with the
  # variable replaced by `Muro__Fix`. The dual symbol unfolds by one
  # `Muro__DualStep`, so the dual body is not written out by hand.
  defp ty(:end, _scope, _syn, _pay, u_eqs, d_eqs, n), do: {"'Muro__End", u_eqs, d_eqs, n}

  defp ty({:send, p, s}, scope, syn, pay, u_eqs, d_eqs, n) do
    {k, u_eqs, d_eqs, n} = ty(s, scope, syn, pay, u_eqs, d_eqs, n)
    {"'Muro__Send " <> paren(pay_ty(p, pay)) <> " " <> paren(k), u_eqs, d_eqs, n}
  end

  defp ty({:recv, p, s}, scope, syn, pay, u_eqs, d_eqs, n) do
    {k, u_eqs, d_eqs, n} = ty(s, scope, syn, pay, u_eqs, d_eqs, n)
    {"'Muro__Recv " <> paren(pay_ty(p, pay)) <> " " <> paren(k), u_eqs, d_eqs, n}
  end

  defp ty({:choose, a, b}, scope, syn, pay, u_eqs, d_eqs, n) do
    choice("Muro__Choose", @pick0, @pick1, a, b, scope, syn, pay, u_eqs, d_eqs, n)
  end

  defp ty({:branch, a, b}, scope, syn, pay, u_eqs, d_eqs, n) do
    choice("Muro__Offer", @pick0, @pick1, a, b, scope, syn, pay, u_eqs, d_eqs, n)
  end

  defp ty({:isend, _, a, b}, scope, syn, pay, u_eqs, d_eqs, n) do
    choice("Muro__Choose", @b0, @b1, a, b, scope, syn, pay, u_eqs, d_eqs, n)
  end

  defp ty({:irecv, _, a, b}, scope, syn, pay, u_eqs, d_eqs, n) do
    choice("Muro__Offer", @b0, @b1, a, b, scope, syn, pay, u_eqs, d_eqs, n)
  end

  defp ty({:rec, x, s}, scope, syn, pay, u_eqs, d_eqs, n) do
    sym = "muro__r#{n}"
    scope = Map.put(scope, x, sym)
    {body, u_eqs, d_eqs, n} = ty(s, scope, syn, pay, u_eqs, d_eqs, n + 1)
    u_eq = "  Muro__Unfold #{quoted(sym)} = #{body}"

    u_dual =
      "  Muro__Unfold #{quoted(sym <> "__d")} = Muro__DualStep (Muro__Unfold #{quoted(sym)}) #{quoted(sym)} #{quoted(sym <> "__d")}"

    d1 = "  Muro__DualSym #{quoted(sym)} = #{quoted(sym <> "__d")}"
    d2 = "  Muro__DualSym #{quoted(sym <> "__d")} = #{quoted(sym)}"
    {"'Muro__Fix " <> quoted(sym), u_eqs ++ [u_eq, u_dual], d_eqs ++ [d1, d2], n}
  end

  defp ty({:svar, x}, scope, _syn, _pay, u_eqs, d_eqs, n) do
    {"'Muro__Fix " <> quoted(Map.fetch!(scope, x)), u_eqs, d_eqs, n}
  end

  defp ty({:sess, name, []}, _scope, syn, _pay, u_eqs, d_eqs, n) do
    {Map.fetch!(syn, name), u_eqs, d_eqs, n}
  end

  defp choice(con, l, r, a, b, scope, syn, pay, u_eqs, d_eqs, n) do
    {ta, u_eqs, d_eqs, n} = ty(a, scope, syn, pay, u_eqs, d_eqs, n)
    {tb, u_eqs, d_eqs, n} = ty(b, scope, syn, pay, u_eqs, d_eqs, n)

    text =
      "'" <> con <> " " <> quoted(l) <> " " <> paren(ta) <> " " <> quoted(r) <> " " <> paren(tb)

    {text, u_eqs, d_eqs, n}
  end

  defp pay_ty(ty, pay) do
    {:ok, text} = pay.(ty)
    text
  end

  # `Muro__Swap` and `Muro__DualStep` are only named from a recursive
  # unfold. Emitting them for a finite protocol would be an unused binding.
  defp families(u_eqs, d_eqs) do
    rec? = u_eqs != []
    u_eqs = if u_eqs == [], do: ["  Muro__Unfold \"muro__none\" = 'Muro__End"], else: u_eqs
    d_eqs = if d_eqs == [], do: ["  Muro__DualSym \"muro__none\" = \"muro__none\""], else: d_eqs
    step = if rec?, do: step_families(), else: ""

    """
    type family Muro__Dual (s :: Muro__S) :: Muro__S where
      Muro__Dual 'Muro__End = 'Muro__End
      Muro__Dual ('Muro__Send a k) = 'Muro__Recv a (Muro__Dual k)
      Muro__Dual ('Muro__Recv a k) = 'Muro__Send a (Muro__Dual k)
      Muro__Dual ('Muro__Choose l a r b) = 'Muro__Offer l (Muro__Dual a) r (Muro__Dual b)
      Muro__Dual ('Muro__Offer l a r b) = 'Muro__Choose l (Muro__Dual a) r (Muro__Dual b)
      Muro__Dual ('Muro__Fix n) = 'Muro__Fix (Muro__DualSym n)

    type family Muro__DualSym (n :: MuroSym.Symbol) :: MuroSym.Symbol where
    #{Enum.join(d_eqs, "\n")}
    #{step}type family Muro__Unfold (n :: MuroSym.Symbol) :: Muro__S where
    #{Enum.join(u_eqs, "\n")}
    """
  end

  defp step_families do
    """
    type family Muro__Swap (n :: MuroSym.Symbol) (src :: MuroSym.Symbol) (dst :: MuroSym.Symbol) :: MuroSym.Symbol where
      Muro__Swap src src dst = dst
      Muro__Swap n src dst = n

    type family Muro__DualStep (s :: Muro__S) (src :: MuroSym.Symbol) (dst :: MuroSym.Symbol) :: Muro__S where
      Muro__DualStep 'Muro__End src dst = 'Muro__End
      Muro__DualStep ('Muro__Send a k) src dst = 'Muro__Recv a (Muro__DualStep k src dst)
      Muro__DualStep ('Muro__Recv a k) src dst = 'Muro__Send a (Muro__DualStep k src dst)
      Muro__DualStep ('Muro__Choose l a r b) src dst = 'Muro__Offer l (Muro__DualStep a src dst) r (Muro__DualStep b src dst)
      Muro__DualStep ('Muro__Offer l a r b) src dst = 'Muro__Choose l (Muro__DualStep a src dst) r (Muro__DualStep b src dst)
      Muro__DualStep ('Muro__Fix n) src dst = 'Muro__Fix (Muro__Swap n src dst)
    """
  end

  defp runtime(fam) do
    """
    data Muro__S
      = Muro__End
      | Muro__Send MuroKind.Type Muro__S
      | Muro__Recv MuroKind.Type Muro__S
      | Muro__Choose MuroSym.Symbol Muro__S MuroSym.Symbol Muro__S
      | Muro__Offer MuroSym.Symbol Muro__S MuroSym.Symbol Muro__S
      | Muro__Fix MuroSym.Symbol

    #{fam}
    data Muro__Msg
      = Muro__MNat MuroNat.Natural
      | Muro__MBit MuroNat.Natural
      | Muro__MUnit
      | Muro__MPair Muro__Msg Muro__Msg
      | Muro__MCon MuroP.String [Muro__Msg]
      | Muro__MLab MuroNat.Natural
      | Muro__MOpt (MuroP.Maybe Muro__Msg)
      | Muro__MU8 MuroWord.Word8
      | Muro__MU32 MuroWord.Word32
      | Muro__MU64 MuroWord.Word64
      | Muro__MI64 MuroInt.Int64
      | Muro__MBool MuroP.Bool
      | Muro__MStr MuroP.String
      | Muro__MBytes Muro__Bytes

    data Muro__Bit = Muro__B0 | Muro__B1
      deriving (MuroP.Eq, MuroP.Show)

    data Muro__Chan (s :: Muro__S) = Muro__Chan (MuroRef.IORef [Muro__Msg]) (MuroRef.IORef [Muro__Msg])

    data Muro__Br a b = Muro__Br0 a | Muro__Br1 b

    class Muro__Pay a where
      muro__box :: a -> Muro__Msg
      muro__unbox :: Muro__Msg -> a

    instance Muro__Pay MuroNat.Natural where
      muro__box muro__g0 = Muro__MNat muro__g0
      muro__unbox (Muro__MNat muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay () where
      muro__box () = Muro__MUnit
      muro__unbox Muro__MUnit = ()
      muro__unbox _ = muro__abort

    instance Muro__Pay Muro__Bit where
      muro__box Muro__B0 = Muro__MBit 0
      muro__box Muro__B1 = Muro__MBit 1
      muro__unbox (Muro__MBit 0) = Muro__B0
      muro__unbox (Muro__MBit 1) = Muro__B1
      muro__unbox _ = muro__abort

    instance (Muro__Pay a, Muro__Pay b) => Muro__Pay (Muro__Pair a b) where
      muro__box (Muro__Pair muro__g0 muro__g1) = Muro__MPair (muro__box muro__g0) (muro__box muro__g1)
      muro__unbox (Muro__MPair muro__g0 muro__g1) = Muro__Pair (muro__unbox muro__g0) (muro__unbox muro__g1)
      muro__unbox _ = muro__abort

    instance Muro__Pay a => Muro__Pay (Muro__Opt a) where
      muro__box Muro__None = Muro__MOpt MuroP.Nothing
      muro__box (Muro__Some muro__g0) = Muro__MOpt (MuroP.Just (muro__box muro__g0))
      muro__unbox (Muro__MOpt MuroP.Nothing) = Muro__None
      muro__unbox (Muro__MOpt (MuroP.Just muro__g0)) = Muro__Some (muro__unbox muro__g0)
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroP.Bool where
      muro__box muro__g0 = Muro__MBool muro__g0
      muro__unbox (Muro__MBool muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroP.String where
      muro__box muro__g0 = Muro__MStr muro__g0
      muro__unbox (Muro__MStr muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroWord.Word8 where
      muro__box muro__g0 = Muro__MU8 muro__g0
      muro__unbox (Muro__MU8 muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroWord.Word32 where
      muro__box muro__g0 = Muro__MU32 muro__g0
      muro__unbox (Muro__MU32 muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroWord.Word64 where
      muro__box muro__g0 = Muro__MU64 muro__g0
      muro__unbox (Muro__MU64 muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay MuroInt.Int64 where
      muro__box muro__g0 = Muro__MI64 muro__g0
      muro__unbox (Muro__MI64 muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    instance Muro__Pay Muro__Bytes where
      muro__box muro__g0 = Muro__MBytes muro__g0
      muro__unbox (Muro__MBytes muro__g0) = muro__g0
      muro__unbox _ = muro__abort

    muro__send :: Muro__Pay a => Muro__Chan ('Muro__Send a k) -> a -> MuroP.IO (Muro__Chan k)
    muro__send (Muro__Chan muro__g0 muro__g1) muro__g2 =
      MuroRef.modifyIORef' muro__g0 (\\muro__g3 -> muro__g3 MuroP.++ [muro__box muro__g2]) MuroP.>>
      MuroP.return (Muro__Chan muro__g0 muro__g1)

    muro__recv :: Muro__Pay a => Muro__Chan ('Muro__Recv a k) -> MuroP.IO (a, Muro__Chan k)
    muro__recv (Muro__Chan muro__g0 muro__g1) =
      MuroRef.readIORef muro__g1 MuroP.>>= \\muro__g2 ->
        case muro__g2 of
          [] -> muro__abort
          muro__g3 : muro__g4 ->
            MuroRef.writeIORef muro__g1 muro__g4 MuroP.>>
            MuroP.return (muro__unbox muro__g3, Muro__Chan muro__g0 muro__g1)

    muro__pick0 :: Muro__Chan ('Muro__Choose l a r b) -> MuroPx.Proxy l -> MuroP.IO (Muro__Chan a)
    muro__pick0 (Muro__Chan muro__g0 muro__g1) _ =
      MuroRef.modifyIORef' muro__g0 (\\muro__g2 -> muro__g2 MuroP.++ [Muro__MLab 0]) MuroP.>>
      MuroP.return (Muro__Chan muro__g0 muro__g1)

    muro__pick1 :: Muro__Chan ('Muro__Choose l a r b) -> MuroPx.Proxy r -> MuroP.IO (Muro__Chan b)
    muro__pick1 (Muro__Chan muro__g0 muro__g1) _ =
      MuroRef.modifyIORef' muro__g0 (\\muro__g2 -> muro__g2 MuroP.++ [Muro__MLab 1]) MuroP.>>
      MuroP.return (Muro__Chan muro__g0 muro__g1)

    muro__offer :: Muro__Chan ('Muro__Offer l a r b) -> MuroP.IO (Muro__Br (Muro__Chan a) (Muro__Chan b))
    muro__offer (Muro__Chan muro__g0 muro__g1) =
      MuroRef.readIORef muro__g1 MuroP.>>= \\muro__g2 ->
        case muro__g2 of
          Muro__MLab 0 : muro__g3 ->
            MuroRef.writeIORef muro__g1 muro__g3 MuroP.>>
            MuroP.return (Muro__Br0 (Muro__Chan muro__g0 muro__g1))
          Muro__MLab 1 : muro__g3 ->
            MuroRef.writeIORef muro__g1 muro__g3 MuroP.>>
            MuroP.return (Muro__Br1 (Muro__Chan muro__g0 muro__g1))
          _ -> muro__abort

    muro__unfold :: Muro__Chan ('Muro__Fix n) -> Muro__Chan (Muro__Unfold n)
    muro__unfold (Muro__Chan muro__g0 muro__g1) = Muro__Chan muro__g0 muro__g1

    muro__end :: Muro__Chan 'Muro__End -> MuroP.IO ()
    muro__end (Muro__Chan _ _) = MuroP.return ()

    muro__lab0 :: MuroPx.Proxy "pick0"
    muro__lab0 = MuroPx.Proxy

    muro__lab1 :: MuroPx.Proxy "pick1"
    muro__lab1 = MuroPx.Proxy

    muro__bit0 :: MuroPx.Proxy "b0"
    muro__bit0 = MuroPx.Proxy

    muro__bit1 :: MuroPx.Proxy "b1"
    muro__bit1 = MuroPx.Proxy

    muro__ends :: MuroP.IO (Muro__Chan s, Muro__Chan (Muro__Dual s))
    muro__ends =
      MuroRef.newIORef ([] :: [Muro__Msg]) MuroP.>>= \\muro__g0 ->
        MuroRef.newIORef ([] :: [Muro__Msg]) MuroP.>>= \\muro__g1 ->
          MuroP.return (Muro__Chan muro__g0 muro__g1, Muro__Chan muro__g1 muro__g0)
    """
  end

  defp opener(decl, syn) do
    name = Map.fetch!(syn, decl.name)
    fun = open_name(decl.name)

    """
    #{fun} :: MuroP.IO (Muro__Chan #{name}, Muro__Chan (Muro__Dual #{name}))
    #{fun} = muro__ends
    """
    |> String.trim_trailing()
  end

  defp exports(decls, syn) do
    base = [
      "Muro__S(Muro__End, Muro__Send, Muro__Recv, Muro__Choose, Muro__Offer, Muro__Fix)",
      "Muro__Dual",
      "Muro__Unfold",
      "Muro__Msg(Muro__MNat, Muro__MBit, Muro__MUnit, Muro__MPair, Muro__MCon, Muro__MLab, Muro__MOpt, Muro__MU8, Muro__MU32, Muro__MU64, Muro__MI64, Muro__MBool, Muro__MStr, Muro__MBytes)",
      "Muro__Bit(Muro__B0, Muro__B1)",
      "Muro__Chan(Muro__Chan)",
      "Muro__Br(Muro__Br0, Muro__Br1)",
      "Muro__Pay(muro__box, muro__unbox)",
      "muro__send",
      "muro__recv",
      "muro__pick0",
      "muro__pick1",
      "muro__offer",
      "muro__unfold",
      "muro__end",
      "muro__ends",
      "muro__lab0",
      "muro__lab1",
      "muro__bit0",
      "muro__bit1"
    ]

    syns = Enum.map(decls, &Map.fetch!(syn, &1.name))
    opens = Enum.map(decls, &open_name(&1.name))
    base ++ syns ++ opens
  end

  @doc false
  def synonym(name), do: "Muro__P_" <> type_base(name)

  @doc false
  def open_name(name), do: "muro__open_" <> value_base(name)

  defp type_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc =~ ~r/^[A-Z]/ -> enc
      enc =~ ~r/^[a-z]/ -> upfirst(enc) <> "'"
      true -> "N" <> enc
    end
  end

  defp value_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc == "" -> "v_c"
      enc =~ ~r/^[a-z]/ -> enc
      enc =~ ~r/^[A-Z]/ -> downfirst(enc) <> "_c"
      true -> "v" <> enc <> "_c"
    end
  end

  defp upfirst(s) do
    {a, b} = String.split_at(s, 1)
    String.upcase(a) <> b
  end

  defp downfirst(s) do
    {a, b} = String.split_at(s, 1)
    String.downcase(a) <> b
  end

  defp paren("'Muro__End"), do: "'Muro__End"

  defp paren(s) do
    if String.contains?(s, " ") or String.contains?(s, "->"), do: "(" <> s <> ")", else: s
  end

  defp quoted(s), do: "\"" <> s <> "\""

  defp each([], _fun), do: :ok

  defp each([h | t], fun) do
    case fun.(h) do
      :ok -> each(t, fun)
      other -> other
    end
  end
end
