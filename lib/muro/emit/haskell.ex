defmodule Muro.Emit.Haskell do
  @moduledoc false

  # Haskell image of the `data` types and closed `run` functions of a book.
  #
  # The image is `Muro.IR.elaborate/2` with `closures: true`. One module,
  # `Safe`, `NoImplicitPrelude`, strict fields and strict bindings.
  # A stream field is lazy (`~`), and so is a pair or option field, so a
  # guarded stream is an ordinary lazy value. Muro's checker already
  # guarantees affinity. GHC's `LinearTypes` means exactly once, which is
  # stronger than muro's affine grade (at most once). The default module
  # does not enable that extension. `linear: true` (`--haskell-linear`)
  # is a separate cross-check: a binder this checker grades as linear is
  # a `%1` arrow, and every other binder stays an ordinary arrow.
  #
  # Forcing matches `Muro.IR.Eval`. Every non-codata value is evaluated
  # when Eval would evaluate it. A stream stays lazy only when the layout
  # is positively a stream. An unknown or opaque layout is forced too:
  # at least to weak head normal form, and deeply when the Haskell type
  # can take a `Muro__Rnf` instance without a constraint on a type
  # parameter. A signature carries no `Muro__Rnf` constraint: `nothing`
  # does not determine the parameter, and a bang already enters the
  # value. `Muro__Rnf` reduces a value to `()` in place. The last
  # recursive field of a constructor is the tail call, so a long spine
  # does not build stack. `muro__deep` is that reduction and then the
  # original value. Pair and option fields stay lazy so a stream can sit
  # in them, and the instance walks those fields. A stream field is not
  # walked. A string is forced down its spine, because a bang stops at
  # the first cons. A stream is built without running its first step.
  # The seed and the captures are forced at construction. The step runs
  # when the head or the tail is demanded.
  #
  # `NoGeneralizedNewtypeDeriving` is required: GHC2021 enables that
  # extension, and `Safe` rejects it.

  alias Muro.Emit.NatPrim
  alias Muro.IR

  @half 9_223_372_036_854_775_808
  @u64 18_446_744_073_709_551_616
  @i64_min -9_223_372_036_854_775_808
  @i64_max 9_223_372_036_854_775_807

  @refuse_kinds [:choreography, :family, :temporal, :conform, :meet]

  @keywords MapSet.new(~w(
    case class data default deriving do else foreign if import in infix infixl infixr
    instance let module newtype of then type where as hiding qualified forall mdo rec
    proc family role pattern stock anyclass via group by using static ccall stdcall
    capi prim javascript interruptible unsafe safe export
  ))

  @qualifiers ~w(MuroP MuroNat MuroWord MuroInt MuroBits)

  @qual_alias %{
    p: {:qual_murop, "MuroP"},
    nat: {:qual_muronat, "MuroNat"},
    word: {:qual_muroword, "MuroWord"},
    int: {:qual_muroint, "MuroInt"},
    bits: {:qual_murobits, "MuroBits"}
  }

  @qual_imports [
    {:qual_murop, "import qualified Prelude as MuroP"},
    {:qual_muronat, "import qualified Numeric.Natural as MuroNat"},
    {:qual_muroword, "import qualified Data.Word as MuroWord"},
    {:qual_muroint, "import qualified Data.Int as MuroInt"},
    {:qual_murobits, "import qualified Data.Bits as MuroBits"}
  ]

  @doc false
  def render(book, path, opts \\ [])

  def render(book, path, opts) when is_list(book) and is_binary(path) and is_list(opts) do
    case Muro.Emit.BufRefuse.prepare(book, :haskell) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        render_f32(book, path, opts)
    end
  end

  def render(_book, path, _opts) when is_binary(path), do: {:error, "#{path} has no run to emit"}

  defp render_f32(book, path, opts) do
    case Muro.Emit.F32Refuse.prepare(book, :haskell) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_image(book, path, opts) do
          {:ok, src} -> {:ok, Muro.Emit.F32Refuse.banner(:haskell, notes) <> src}
          other -> other
        end
    end
  end

  defp render_image(book, path, opts) when is_list(book) and is_binary(path) and is_list(opts) do
    linear = Keyword.get(opts, :linear, false) == true
    book = Muro.Prelude.for_emit(book)
    book = if linear, do: keep_linear(book), else: Muro.Grade.erase_book(book)

    with :ok <- Muro.Fail.refuse_emit(book),
         {:ok, plan} <- gate(book),
         {:ok, image} <- compile(book, path, plan, linear) do
      {:ok, source(image, path)}
    end
  end

  # A supported session is emitted. An unsupported session is refused at
  # that declaration, including when a conformance comes later. A book
  # whose sessions are supported is still refused at the first
  # choreography, family, temporal formula, conformance, or meeting.
  defp gate(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in @refuse_kinds)) do
      nil ->
        plan_sessions(Enum.filter(book, &(Map.get(&1, :kind) == :session)))

      decl ->
        earlier =
          book
          |> Enum.take_while(&(Map.get(&1, :kind) not in @refuse_kinds))
          |> Enum.filter(&(Map.get(&1, :kind) == :session))

        case Muro.Emit.Haskell.Session.plan(earlier) do
          {:ok, _} ->
            {:error, located(decl, "haskell: #{decl.kind} #{decl.name} is not emitted")}

          {:error, sdecl, reason} ->
            {:error, session_error(sdecl, reason)}
        end
    end
  end

  defp plan_sessions(decls) do
    case Muro.Emit.Haskell.Session.plan(decls) do
      {:ok, plan} -> {:ok, plan}
      {:error, decl, reason} -> {:error, session_error(decl, reason)}
    end
  end

  defp session_error(decl, reason) do
    located(decl, "haskell: session #{decl.name} is not emitted: #{reason}")
  end

  # Exact 1 stays `:linear`. Every other grade pair delegates to
  # `Muro.Grade.erase/1`, keeping reusable pairs as `:reuse` and erasing
  # other pairs (including grade 0) to `:affine` so host fields keep
  # their slot. An atom quantity is already a kernel grade and stays.
  defp keep_linear({:grade, _, _} = q) do
    if Muro.Grade.kernel_qty(q) == :linear, do: :linear, else: Muro.Grade.erase(q)
  end

  defp keep_linear(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&keep_linear/1) |> List.to_tuple()
  end

  defp keep_linear(t) when is_list(t), do: Enum.map(t, &keep_linear/1)

  defp keep_linear(t) when is_map(t) do
    Map.new(t, fn {k, v} -> {k, keep_linear(v)} end)
  end

  defp keep_linear(t), do: t

  defp compile(book, path, plan, linear) do
    book = Muro.Emit.F32Refuse.drop_imported_types(book)
    has_user_data = Enum.any?(book, &Muro.Emit.QuotientRaw.user_data?/1)
    has_run = Enum.any?(book, &(Map.get(&1, :mode) == :run))

    cond do
      not has_run and not has_user_data and plan.decls == [] ->
        {:error, "#{path} has no run to emit"}

      true ->
        funs =
          if has_run, do: IR.elaborate(book, closures: true, refuse_f32: true), else: {:ok, []}

        case funs do
          {:ok, funs} ->
            book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
            data_defs = Enum.filter(book, &(Map.get(&1, :kind) == :data))
            build(book, data_defs, Enum.map(funs, &IR.normalize_fun/1), path, plan, linear)

          {:error, reason} ->
            {:error, elab_error(reason)}
        end
    end
  end

  defp elab_error({:named, reason, name}) when is_binary(reason),
    do: "haskell: #{label(reason)} in #{name}"

  defp elab_error(reason) when is_binary(reason), do: "haskell: #{label(reason)}"
  defp elab_error(_), do: "haskell: unsupported"

  defp label("c:" <> rest), do: rest
  defp label(other), do: other

  defp build(book, data_defs, funs, path, plan, linear) do
    init_state()
    data = Map.new(data_defs, &{&1.name, &1})
    atoms = Muro.Ast.atoms(book)

    with :ok <- check_atoms(atoms, data) do
      used =
        if(plan.decls == [], do: reserved(), else: MapSet.union(reserved(), session_reserved()))

      {type_hs, used} = claim_types(data_defs, atoms, used)
      {ctors, used} = claim_ctors(data_defs, atoms, type_hs, used)
      {fun_hs, used} = claim_funs(funs, used)
      tparams = claim_tparams(data_defs, atoms)

      env = %{
        book: book,
        path: path,
        data: data,
        order: Enum.map(data_defs, & &1.name),
        atoms: atoms,
        type_hs: type_hs,
        ctors: ctors,
        tparams: tparams,
        funs: funs,
        fun_by: Map.new(funs, &{fun_key(&1), &1}),
        fun_hs: fun_hs,
        used: used,
        globals: used,
        locals: %{},
        erased: MapSet.new(),
        fun: nil,
        tmp: 0,
        cur_tparams: %{},
        linear: linear
      }

      with {:ok, fields} <- data_fields(env),
           env = Map.put(env, :fields, fields),
           env = Map.put(env, :no_derive, no_derive(env)),
           env = Map.put(env, :spine, spine_graph(env)),
           {:ok, session, session_needs, pay, pay_needs} <- session_image(env, plan) do
        {data_src, data_needs, inst_src, inst_needs} = data_source(env)

        case runs_source(env) do
          {:ok, fun_src, exported, funs_needs} ->
            {deep_ground, deep_user, deep_needs} =
              deep_parts(
                env,
                linear,
                funs_needs,
                data_needs,
                session_needs,
                pay_needs,
                inst_needs
              )

            {:ok,
             %{
               data: data_src,
               data_needs: data_needs,
               instances: inst_src,
               inst_needs: inst_needs,
               funs: fun_src,
               funs_needs: funs_needs,
               exported: exported,
               env: env,
               linear: linear,
               session: session,
               session_needs: session_needs,
               pay: pay,
               pay_needs: pay_needs,
               deep_ground: deep_ground,
               deep_user: deep_user,
               deep_needs: deep_needs
             }}

          {:error, _} = err ->
            err
        end
      end
    end
  end

  defp check_atoms([], _data), do: :ok

  defp check_atoms(_atoms, data) do
    if Map.has_key?(data, "Atom"), do: {:error, "haskell: unsupported in Atom"}, else: :ok
  end

  defp generated?(fun), do: Map.get(fun, :generated, false) == true
  defp fun_key(fun), do: if(generated?(fun), do: {:gen, fun.name}, else: fun.name)

  # -- names -----------------------------------------------------------------

  defp reserved do
    MapSet.new(
      @qualifiers ++
        [
          "muro__rnf",
          "muro__deep",
          "Muro__Rnf",
          "Muro__Empty",
          "Muro__Pair",
          "Muro__Opt",
          "Muro__Stream",
          "Muro__Bytes",
          "Muro__BytesNil",
          "Muro__BytesCons",
          "Muro__Some",
          "Muro__None"
        ] ++
        helper_names() ++ MapSet.to_list(@keywords)
    )
  end

  # Claimed only when the module emits a session, so a book with no
  # session keeps today's name supply.
  defp session_reserved do
    MapSet.new(~w(
      MuroKind MuroSym MuroRef MuroPx
      Muro__S Muro__End Muro__Send Muro__Recv Muro__Choose Muro__Offer Muro__Fix
      Muro__Chan Muro__Msg Muro__MNat Muro__MBit Muro__MUnit Muro__MPair Muro__MCon
      Muro__MLab Muro__MOpt Muro__MU8 Muro__MU32 Muro__MU64 Muro__MI64 Muro__MBool
      Muro__MStr Muro__MBytes Muro__Bit Muro__B0 Muro__B1 Muro__Br Muro__Br0 Muro__Br1
      Muro__Pay muro__box muro__unbox Muro__Dual Muro__DualSym Muro__Swap Muro__DualStep
      Muro__Unfold muro__send muro__recv muro__pick0 muro__pick1 muro__offer muro__unfold
      muro__end muro__ends muro__lab0 muro__lab1 muro__bit0 muro__bit1
      Muro__Deep muro__deepL
    ))
  end

  defp session_image(_env, %{decls: []}), do: {:ok, nil, MapSet.new(), "", MapSet.new()}

  defp session_image(env, plan) do
    try do
      {sess, session_needs} =
        collect_needs(fn ->
          anchor_session()

          case Muro.Emit.Haskell.Session.render(plan, &payload_hs(env, &1)) do
            {:ok, src} -> src
            {:error, decl, reason} -> throw({:session_refuse, decl, reason})
          end
        end)

      {pay, pay_needs} = collect_needs(fn -> data_pay(env) end)
      {:ok, sess, session_needs, pay, pay_needs}
    catch
      {:session_refuse, decl, reason} -> {:error, session_error(decl, reason)}
    end
  end

  defp anchor_session do
    q(:nat, "Natural")
    q(:p, "IO")
    q(:word, "Word8")
    q(:int, "Int64")
    need(:pair)
    need(:opt)
    need(:bytes)
    need(:muro__abort)
  end

  # Session payloads are the protocol's types, not IR layouts.
  # A user data type is payable when every field is, so the box
  # instance can rebuild it. A stream, a function, a record, or a
  # vector is not a payload.
  defp payload_hs(_env, :nat), do: {:ok, q(:nat, "Natural")}
  defp payload_hs(_env, :bit), do: {:ok, "Muro__Bit"}
  defp payload_hs(_env, :unit), do: {:ok, "()"}

  defp payload_hs(env, {:pair, a, b}) do
    with {:ok, ta} <- payload_hs(env, a),
         {:ok, tb} <- payload_hs(env, b) do
      need(:pair)
      {:ok, "Muro__Pair " <> pay_paren(ta) <> " " <> pay_paren(tb)}
    end
  end

  defp payload_hs(env, {:dat, "Atom", args}) do
    cond do
      env.atoms == [] -> {:error, "unknown"}
      args != [] -> {:error, "payload"}
      true -> {:ok, Map.fetch!(env.type_hs, "Atom")}
    end
  end

  defp payload_hs(env, {:dat, name, args}) do
    cond do
      not Map.has_key?(env.data, name) ->
        {:error, "unknown"}

      not payable_data?(env, name, MapSet.new()) ->
        {:error, "payload"}

      true ->
        payload_dat(env, name, args)
    end
  end

  defp payload_hs(_env, _), do: {:error, "payload"}

  defp payload_dat(env, name, args) do
    d = Map.fetch!(env.data, name)
    params = Map.get(d, :params, [])

    if length(args) != length(params) do
      {:error, "payload"}
    else
      keep = MapSet.new(type_positions(d))

      rendered =
        args
        |> Enum.with_index()
        |> Enum.reduce_while({:ok, []}, fn {ty, i}, {:ok, acc} ->
          case payload_hs(env, ty) do
            {:ok, text} ->
              acc = if MapSet.member?(keep, i), do: acc ++ [pay_paren(text)], else: acc
              {:cont, {:ok, acc}}

            {:error, _} = err ->
              {:halt, err}
          end
        end)

      case rendered do
        {:ok, texts} ->
          {:ok, Enum.join([Map.fetch!(env.type_hs, name) | texts], " ")}

        err ->
          err
      end
    end
  end

  defp pay_paren(s) do
    if String.contains?(s, " ") or String.contains?(s, "->"), do: "(" <> s <> ")", else: s
  end

  defp payable_data?(env, name, seen) do
    cond do
      MapSet.member?(seen, name) ->
        true

      not Map.has_key?(env.data, name) ->
        false

      true ->
        d = Map.fetch!(env.data, name)
        seen = MapSet.put(seen, name)

        Enum.all?(d.ctors, fn c ->
          lays = Map.get(env.fields, {name, c.name}, [])
          Enum.all?(lays, &payable_lay?(env, &1, seen))
        end)
    end
  end

  defp payable_lay?(_env, lay, _seen)
       when lay in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice, :empty],
       do: true

  defp payable_lay?(env, {:pair, a, b}, seen),
    do: payable_lay?(env, a, seen) and payable_lay?(env, b, seen)

  defp payable_lay?(env, {:opt, a}, seen), do: payable_lay?(env, a, seen)
  defp payable_lay?(_env, {:tparam, _}, _seen), do: true
  defp payable_lay?(env, {:data, n}, seen) when is_binary(n), do: payable_data?(env, n, seen)

  defp payable_lay?(env, {:data, n, args}, seen) when is_binary(n) and is_list(args) do
    payable_data?(env, n, seen) and
      Enum.all?(args, fn
        :opaque -> true
        a -> payable_lay?(env, a, seen)
      end)
  end

  defp payable_lay?(_, _, _), do: false

  defp data_pay(env) do
    names =
      if(env.atoms == [], do: [], else: ["Atom"]) ++
        Enum.filter(env.order, &payable_data?(env, &1, MapSet.new()))

    Enum.map_join(names, "", &pay_instance(env, &1))
  end

  defp pay_instance(env, name) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = Map.get(env.tparams, name, %{})
    d = Map.get(env.data, name) || %{params: [], ctors: []}
    ordered = if name == "Atom", do: [], else: type_params(d)
    ctor_names = if name == "Atom", do: env.atoms, else: Enum.map(d.ctors, & &1.name)
    ptxt = param_text(pmap, ordered)
    env = %{env | cur_tparams: pmap}
    lays = Enum.flat_map(ctor_names, fn c -> Map.get(env.fields, {name, c}, []) end)

    needed =
      lays
      |> Enum.reduce(MapSet.new(), &pay_vars/2)
      |> Enum.filter(&Map.has_key?(pmap, &1))
      |> Enum.map(&Map.fetch!(pmap, &1))

    ctx = class_constraint("Muro__Pay", needed)
    head_ty = if ptxt == "", do: tname, else: "(" <> tname <> ptxt <> ")"
    need(:muro__abort)

    body =
      if ctor_names == [] do
        """
          muro__box muro__g0 = case muro__g0 of {}
          muro__unbox _ = muro__abort
        """
      else
        boxes = Enum.map_join(ctor_names, "\n", &pay_box(env, name, &1))
        unboxes = Enum.map_join(ctor_names, "\n", &pay_unbox(env, name, &1))

        """
        #{boxes}
        #{unboxes}
          muro__unbox _ = muro__abort
        """
      end

    "instance #{ctx}Muro__Pay #{head_ty} where\n" <> body
  end

  defp pay_box(env, name, cname) do
    c = Map.fetch!(env.ctors, {name, cname})
    lays = Map.get(env.fields, {name, cname}, [])

    if lays == [] do
      "  muro__box #{c} = Muro__MCon #{string_lit(c)} []"
    else
      pats = field_pats(lays)
      boxed = Enum.map_join(0..(length(lays) - 1), ", ", &"muro__box muro__g#{&1}")
      "  muro__box (#{c} #{pats}) = Muro__MCon #{string_lit(c)} [#{boxed}]"
    end
  end

  defp pay_unbox(env, name, cname) do
    c = Map.fetch!(env.ctors, {name, cname})
    lays = Map.get(env.fields, {name, cname}, [])
    lit = string_lit(c)

    if lays == [] do
      "  muro__unbox (Muro__MCon #{lit} []) = #{c}"
    else
      pats = Enum.map_join(0..(length(lays) - 1), ", ", &"muro__g#{&1}")
      args = Enum.map_join(0..(length(lays) - 1), " ", &"(muro__unbox muro__g#{&1})")
      "  muro__unbox (Muro__MCon #{lit} [#{pats}]) = #{c} #{args}"
    end
  end

  defp pay_vars({:tparam, x}, acc), do: MapSet.put(acc, x)
  defp pay_vars({:stream, _}, acc), do: acc
  defp pay_vars({:fn, _, _}, acc), do: acc

  defp pay_vars(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &pay_vars/2)

  defp pay_vars(t, acc) when is_list(t), do: Enum.reduce(t, acc, &pay_vars/2)
  defp pay_vars(_, acc), do: acc

  defp field_pats(lays) do
    Enum.map_join(0..(length(lays) - 1), " ", &"muro__g#{&1}")
  end

  defp param_text(_pmap, []), do: ""

  defp param_text(pmap, ordered) do
    " " <> Enum.map_join(ordered, " ", &Map.fetch!(pmap, &1))
  end

  defp class_constraint(_class, []), do: ""
  defp class_constraint(class, [one]), do: "#{class} #{one} => "

  defp class_constraint(class, many),
    do: "(" <> Enum.map_join(many, ", ", &"#{class} #{&1}") <> ") => "

  # `muro__deepL` is emitted only when a linear binder is forced.
  # Ground instances for optional runtime types are emitted only when
  # that type is already in the module.
  defp deep_parts(env, linear, funs_needs, data_needs, session_needs, pay_needs, inst_needs) do
    if linear and MapSet.member?(funs_needs, :muro__deepL) do
      present =
        [funs_needs, data_needs, session_needs, pay_needs, inst_needs]
        |> Enum.reduce(MapSet.new(), &MapSet.union/2)
        |> close_needs()

      {{ground, user}, needs} =
        collect_needs(fn ->
          {deep_ground(present), deep_user(env)}
        end)

      {ground, user, needs}
    else
      {"", "", MapSet.new()}
    end
  end

  # A variable pattern is the linear use of a Prelude type. `(:)` is
  # unrestricted, so matching a linear `String` on it is not a use
  # (GHC 9.6, GHC-18872). The instance forces weak head normal form.
  # `muro__deep` still walks a `String` spine for an ordinary arrow.
  # A type declared in this module has linear fields when LinearTypes
  # is on, so those instances rebuild the constructor and walk every
  # field that is not a stream. Pair and option fields are lazy, so
  # the walk is a `case` before the constructor, not a thunk in the field.
  defp deep_ground(present) do
    parts = [
      deep_class(),
      deep_whnf(q(:nat, "Natural")),
      deep_unit(),
      deep_whnf(q(:p, "Bool")),
      deep_whnf(q(:p, "String")),
      deep_whnf(q(:word, "Word8")),
      deep_whnf(q(:word, "Word32")),
      deep_whnf(q(:word, "Word64")),
      deep_whnf(q(:int, "Int64")),
      deep_fun()
    ]

    parts = if has?(present, :empty), do: parts ++ [deep_empty()], else: parts
    parts = if has?(present, :pair), do: parts ++ [deep_pair()], else: parts
    parts = if has?(present, :opt), do: parts ++ [deep_opt()], else: parts
    parts = if has?(present, :stream), do: parts ++ [deep_stream()], else: parts
    parts = if has?(present, :bytes), do: parts ++ [deep_bytes()], else: parts
    Enum.join(parts, "")
  end

  defp deep_class do
    """
    class Muro__Deep a where
      muro__deepL :: a %1 -> a
    """
  end

  defp deep_whnf(head) do
    """
    instance Muro__Deep #{head} where
      muro__deepL muro__g0 = case muro__g0 of muro__g1 -> muro__g1
    """
  end

  defp deep_unit do
    """
    instance Muro__Deep () where
      muro__deepL muro__g0 = case muro__g0 of () -> ()
    """
  end

  defp deep_fun do
    """
    instance Muro__Deep (a -> b) where
      muro__deepL muro__g0 = case muro__g0 of muro__g1 -> muro__g1
    """
  end

  defp deep_empty do
    """
    instance Muro__Deep Muro__Empty where
      muro__deepL muro__g0 = case muro__g0 of {}
    """
  end

  defp deep_pair do
    """
    instance (Muro__Deep a, Muro__Deep b) => Muro__Deep (Muro__Pair a b) where
      muro__deepL muro__g0 = case muro__g0 of
        Muro__Pair muro__g1 muro__g2 ->
          case muro__deepL muro__g1 of
            muro__g3 -> case muro__deepL muro__g2 of
              muro__g4 -> Muro__Pair muro__g3 muro__g4
    """
  end

  defp deep_opt do
    """
    instance Muro__Deep a => Muro__Deep (Muro__Opt a) where
      muro__deepL Muro__None = Muro__None
      muro__deepL (Muro__Some muro__g0) =
        case muro__deepL muro__g0 of muro__g1 -> Muro__Some muro__g1
    """
  end

  defp deep_stream do
    """
    instance Muro__Deep (Muro__Stream a) where
      muro__deepL muro__g0 = case muro__g0 of
        Muro__Stream muro__g1 muro__g2 -> Muro__Stream muro__g1 muro__g2
    """
  end

  defp deep_bytes do
    """
    instance Muro__Deep Muro__Bytes where
      muro__deepL Muro__BytesNil = Muro__BytesNil
      muro__deepL (Muro__BytesCons muro__g0 muro__g1) =
        Muro__BytesCons (muro__deepL muro__g0) (muro__deepL muro__g1)
    """
  end

  defp deep_user(env) do
    names = if(env.atoms == [], do: [], else: ["Atom"]) ++ env.order
    Enum.map_join(names, "", &deep_instance(env, &1))
  end

  defp deep_instance(env, name) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = Map.get(env.tparams, name, %{})
    d = Map.get(env.data, name) || %{params: [], ctors: []}
    ordered = if name == "Atom", do: [], else: type_params(d)
    ctor_names = if name == "Atom", do: env.atoms, else: Enum.map(d.ctors, & &1.name)
    ptxt = param_text(pmap, ordered)

    lays =
      Enum.flat_map(ctor_names, fn c ->
        Map.get(env.fields, {name, c}, [])
      end)

    needed =
      lays
      |> Enum.reject(&codata_lay?/1)
      |> Enum.reduce(MapSet.new(), &force_vars/2)
      |> Enum.filter(&Map.has_key?(pmap, &1))
      |> Enum.map(&Map.fetch!(pmap, &1))

    ctx = class_constraint("Muro__Deep", needed)
    head_ty = if ptxt == "", do: tname, else: "(" <> tname <> ptxt <> ")"

    body =
      if ctor_names == [] do
        "  muro__deepL muro__g0 = case muro__g0 of {}\n"
      else
        Enum.map_join(ctor_names, "\n", &deep_equation(env, name, &1)) <> "\n"
      end

    "instance #{ctx}Muro__Deep #{head_ty} where\n" <> body
  end

  defp deep_equation(env, name, cname) do
    c = Map.fetch!(env.ctors, {name, cname})
    lays = Map.get(env.fields, {name, cname}, [])

    if lays == [] do
      "  muro__deepL #{c} = #{c}"
    else
      pats = field_pats(lays)

      args =
        lays
        |> Enum.with_index()
        |> Enum.map_join(" ", fn {lay, i} ->
          if codata_lay?(lay), do: "muro__g#{i}", else: "(muro__deepL muro__g#{i})"
        end)

      "  muro__deepL (#{c} #{pats}) = #{c} #{args}"
    end
  end

  # One process-local supply for every generated binder. Needs for a
  # fragment are collected with that fragment's text and merged only
  # when `source/2` emits it. `lower/3` returns a string, so the supply
  # is not threaded through the environment.
  # `muro__gN` is outside the image of `value_base/1`: `encode/1` writes
  # no underscore, and the keyword and uppercase spellings add `_k`,
  # `_c`, or `_` plus a decimal, never `__`.
  defp init_state, do: Process.put(:muro_hs_state, %{supply: 0, needs: MapSet.new()})

  defp state, do: Process.get(:muro_hs_state) || %{supply: 0, needs: MapSet.new()}

  defp put_state(st), do: Process.put(:muro_hs_state, st)

  defp reset_supply do
    st = state()
    put_state(%{st | supply: 0})
  end

  defp fresh_binder do
    st = state()
    name = "muro__g#{st.supply}"
    put_state(%{st | supply: st.supply + 1})
    name
  end

  defp need(atom) when is_atom(atom) do
    st = state()
    put_state(%{st | needs: MapSet.put(st.needs, atom)})
    atom
  end

  defp q(key, name) do
    {atom, alias} = Map.fetch!(@qual_alias, key)
    need(atom)
    alias <> "." <> name
  end

  # Needs recorded while building a fragment are part of that fragment.
  # The parent set is restored, and only `source/2` merges the fragments
  # it actually emits.
  defp collect_needs(fun) do
    parent = state().needs
    put_state(%{state() | needs: MapSet.new()})

    try do
      result = fun.()
      {result, state().needs}
    after
      put_state(%{state() | needs: parent})
    end
  end

  defp use_helper(atom) when is_atom(atom) do
    need(atom)
    Atom.to_string(atom)
  end

  defp claim_types(data_defs, atoms, used) do
    names = Enum.map(data_defs, & &1.name) ++ if(atoms == [], do: [], else: ["Atom"])

    Enum.reduce(names, {%{}, used}, fn name, {map, used} ->
      {hs, used} = claim(type_base(name), used)
      {Map.put(map, name, hs), used}
    end)
  end

  defp claim_ctors(data_defs, atoms, type_hs, used) do
    rows =
      Enum.flat_map(data_defs, fn d ->
        Enum.map(d.ctors, &{d.name, &1.name})
      end)

    rows = rows ++ Enum.map(atoms, &{"Atom", &1})

    Enum.reduce(rows, {%{}, used}, fn {dname, cname}, {map, used} ->
      base = Map.fetch!(type_hs, dname) <> "_" <> ctor_body(cname)
      {hs, used} = claim(base, used)
      {Map.put(map, {dname, cname}, hs), used}
    end)
  end

  defp claim_funs(funs, used) do
    {src, gen} = Enum.split_with(funs, &(not generated?(&1)))

    {map, used} =
      Enum.reduce(src, {%{}, used}, fn fun, {map, used} ->
        {hs, used} = claim(value_base(fun.name), used)
        {Map.put(map, fun.name, hs), used}
      end)

    Enum.reduce(gen, {map, used}, fn fun, {map, used} ->
      {hs, used} = claim(value_base("muro_" <> fun.name), used)
      {Map.put(map, {:gen, fun.name}, hs), used}
    end)
  end

  defp claim_tparams(data_defs, atoms) do
    rows = data_defs ++ if(atoms == [], do: [], else: [atom_decl()])

    Map.new(rows, fn d ->
      {names, _} =
        Enum.map_reduce(type_params(d), MapSet.new(), fn name, used ->
          {hs, used} = claim(tvar_base(name), used)
          {{name, hs}, used}
        end)

      {d.name, Map.new(names)}
    end)
  end

  defp atom_decl, do: %{name: "Atom", params: []}

  defp claim(base, used) do
    if MapSet.member?(used, base),
      do: claim_n(base, used, 2),
      else: {base, MapSet.put(used, base)}
  end

  defp claim_n(base, used, n) do
    cand = base <> "_" <> Integer.to_string(n)

    if MapSet.member?(used, cand),
      do: claim_n(base, used, n + 1),
      else: {cand, MapSet.put(used, cand)}
  end

  defp type_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc =~ ~r/^[A-Z]/ -> enc
      enc =~ ~r/^[a-z]/ -> upfirst(enc) <> "'"
      true -> "N" <> enc
    end
  end

  defp ctor_body(name), do: type_base(name)

  defp value_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc == "" -> "v_c"
      MapSet.member?(@keywords, enc) -> enc <> "_k"
      enc =~ ~r/^[a-z]/ -> enc
      enc =~ ~r/^[A-Z]/ -> downfirst(enc) <> "_c"
      true -> "v" <> enc <> "_c"
    end
  end

  defp tvar_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc == "" -> "a"
      MapSet.member?(@keywords, enc) -> enc <> "_k"
      enc =~ ~r/^[a-z]/ -> enc
      enc =~ ~r/^[A-Z]/ -> downfirst(enc) <> "_c"
      true -> "a" <> enc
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

  defp module_name(path) do
    path
    |> Path.basename(".muro")
    |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
    |> Enum.map_join(fn part ->
      {first, rest} = String.split_at(part, 1)
      String.upcase(first) <> rest
    end)
    |> case do
      "" -> "Book"
      <<c, _::binary>> = base when c in ?0..?9 -> "Muro" <> base
      base -> base
    end
  end

  # -- data ------------------------------------------------------------------

  defp type_params(d) do
    Enum.flat_map(Map.get(d, :params, []), fn
      {_q, x, a} when is_binary(x) -> if type_type?(a), do: [x], else: []
      _ -> []
    end)
  end

  defp type_positions(d) do
    d
    |> Map.get(:params, [])
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{_q, x, a}, i} when is_binary(x) -> if type_type?(a), do: [i], else: []
      _ -> []
    end)
  end

  defp type_type?(:typ), do: true
  defp type_type?({:ann, t, _}), do: type_type?(t)
  defp type_type?(_), do: false

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_t, acc), do: Enum.reverse(acc)

  defp data_fields(env) do
    Enum.reduce_while(env.order, {:ok, %{}}, fn dname, {:ok, acc} ->
      d = Map.fetch!(env.data, dname)
      tparams = MapSet.new(type_params(d))

      result =
        Enum.reduce_while(d.ctors, {:ok, acc}, fn c, {:ok, acc} ->
          lays =
            c.type
            |> telescope()
            |> Enum.reject(fn {q, _ast, _x} -> q == :erased or IR.erased_qty?(q) end)
            |> Enum.map(fn {_q, ast, _x} -> ast_lay(env, ast, tparams) end)

          case lay_problem(lays) do
            nil -> {:cont, {:ok, Map.put(acc, {dname, c.name}, lays)}}
            kind -> {:halt, {:error, located(d, "haskell: #{kind} in #{dname}")}}
          end
        end)

      case result do
        {:ok, acc} -> {:cont, {:ok, acc}}
        err -> {:halt, err}
      end
    end)
  end

  defp ast_lay(_env, :nat, _), do: :nat
  defp ast_lay(_env, :unit, _), do: :unit
  defp ast_lay(_env, :empty, _), do: :empty
  defp ast_lay(_env, :string, _), do: :string
  defp ast_lay(_env, :bytes, _), do: :slice
  defp ast_lay(_env, :slice, _), do: :slice
  defp ast_lay(_env, :i64, _), do: :i64
  defp ast_lay(_env, :atom, _), do: {:data, "Atom"}
  defp ast_lay(_env, {:word, {:ty, k}, []}, _) when k in [:u8, :u32, :u64], do: k
  defp ast_lay(_env, {:word, :bool, []}, _), do: :wbool
  defp ast_lay(_env, {:word, {:optk, k}, []}, _), do: {:opt, k}
  defp ast_lay(env, {:word, :opt, [a]}, tp), do: {:opt, ast_lay(env, a, tp)}
  defp ast_lay(env, {:ann, t, _}, tp), do: ast_lay(env, t, tp)
  defp ast_lay(env, {:prod, a, b}, tp), do: {:pair, ast_lay(env, a, tp), ast_lay(env, b, tp)}

  defp ast_lay(env, {:pi, q, a, _x, b}, tp) do
    if q == :erased or IR.erased_qty?(q),
      do: :opaque,
      else: {:fn, ast_lay(env, a, tp), ast_lay(env, b, tp)}
  end

  defp ast_lay(env, {:stream, a}, tp), do: {:stream, ast_lay(env, a, tp)}

  defp ast_lay(env, {:nu, x, {:prod, a, {:var, x}}}, tp), do: {:stream, ast_lay(env, a, tp)}

  defp ast_lay(env, {:var, n}, tp) do
    cond do
      MapSet.member?(tp, n) -> {:tparam, n}
      Map.has_key?(env.data, n) -> {:data, n, []}
      true -> :opaque
    end
  end

  defp ast_lay(env, {:def, n}, tp), do: ast_lay(env, {:var, n}, tp)

  # The full application spine, including value indices. `hs_ty/2` keeps
  # the `Type` parameters. Compacting here and indexing with the full
  # telescope drops a `Type` parameter that sits after a value parameter:
  # `Foo (n : Nat) (A : Type)` would be printed `Foo` instead of `Foo a`.
  defp ast_lay(env, {:app, _, _} = t, tp) do
    {head, args} = spine(t, [])

    case ast_lay(env, head, tp) do
      {:data, name, []} -> {:data, name, Enum.map(args, &ast_lay(env, &1, tp))}
      _ -> :opaque
    end
  end

  defp ast_lay(_env, _, _), do: :opaque

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(head, acc), do: {head, acc}

  defp lay_problem(t) when is_list(t), do: Enum.find_value(t, &lay_problem/1)
  defp lay_problem(:opaque), do: "opaque"
  defp lay_problem(:erased), do: "erased"
  defp lay_problem(:empty), do: nil
  defp lay_problem({:fn, a, b}), do: lay_problem(a) || lay_problem(b)
  defp lay_problem({:pair, a, b}), do: lay_problem(a) || lay_problem(b)
  defp lay_problem({:stream, a}), do: lay_problem(a)
  defp lay_problem({:opt, a}), do: lay_problem(a)
  # An opaque data argument is an index the IR could not give a layout,
  # or a type parameter it erased. The index is not a Haskell parameter.
  # A type parameter is recovered from the source type for signatures.
  defp lay_problem({:data, _, args}) when is_list(args) do
    Enum.find_value(args, fn
      :opaque -> nil
      a -> lay_problem(a)
    end)
  end

  defp lay_problem({:data, _}), do: nil
  defp lay_problem({:tparam, _}), do: nil

  defp lay_problem(t) when t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice],
    do: nil

  defp lay_problem(t) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.find_value(&lay_problem/1)

  defp lay_problem(_), do: "opaque"

  defp no_derive(env) do
    names = env.order

    direct =
      names
      |> Enum.filter(fn n ->
        d = Map.fetch!(env.data, n)

        Enum.any?(d.ctors, fn c ->
          bad_derive?(Map.fetch!(env.fields, {n, c.name}))
        end)
      end)
      |> MapSet.new()

    grow_derive(env, names, direct)
  end

  defp grow_derive(env, names, set) do
    more =
      Enum.reduce(names, set, fn n, acc ->
        d = Map.fetch!(env.data, n)

        hit =
          Enum.any?(d.ctors, fn c ->
            Enum.any?(Map.fetch!(env.fields, {n, c.name}), &mentions_bad?(&1, acc))
          end)

        if hit, do: MapSet.put(acc, n), else: acc
      end)

    if MapSet.equal?(more, set), do: set, else: grow_derive(env, names, more)
  end

  defp bad_derive?({:fn, _, _}), do: true
  defp bad_derive?({:stream, _}), do: true
  defp bad_derive?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&bad_derive?/1)
  defp bad_derive?(t) when is_list(t), do: Enum.any?(t, &bad_derive?/1)
  defp bad_derive?(_), do: false

  defp mentions_bad?({:data, n, args}, set),
    do: MapSet.member?(set, n) or Enum.any?(args, &mentions_bad?(&1, set))

  defp mentions_bad?({:data, n}, set), do: MapSet.member?(set, n)

  defp mentions_bad?(t, set) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_bad?(&1, set))

  defp mentions_bad?(t, set) when is_list(t), do: Enum.any?(t, &mentions_bad?(&1, set))
  defp mentions_bad?(_, _), do: false

  defp data_source(env) do
    rows =
      if env.atoms == [] do
        []
      else
        env = %{env | cur_tparams: Map.get(env.tparams, "Atom", %{})}
        [type_block(env, "Atom", env.atoms)]
      end ++
        Enum.map(env.order, fn name ->
          d = Map.fetch!(env.data, name)
          env = %{env | cur_tparams: Map.fetch!(env.tparams, name)}
          ctors = Enum.map(d.ctors, & &1.name)
          type_block(env, name, ctors)
        end)

    data = rows |> Enum.map(&elem(&1, 0)) |> Enum.reject(&(&1 == "")) |> Enum.join("\n")
    inst = rows |> Enum.map(&elem(&1, 2)) |> Enum.reject(&(&1 == "")) |> Enum.join("\n")

    data_needs =
      Enum.reduce(rows, MapSet.new(), fn {_, n, _, _}, acc -> MapSet.union(acc, n) end)

    inst_needs =
      Enum.reduce(rows, MapSet.new(), fn {_, _, _, n}, acc -> MapSet.union(acc, n) end)

    {data, data_needs, inst, inst_needs}
  end

  defp type_block(env, name, ctor_names) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = if is_map(Map.get(env.tparams, name)), do: Map.fetch!(env.tparams, name), else: %{}
    d = Map.get(env.data, name) || %{params: [], ctors: []}
    ordered = type_params(d)

    ptxt =
      ordered
      |> Enum.map_join(" ", &Map.fetch!(pmap, &1))
      |> case do
        "" -> ""
        s -> " " <> s
      end

    env = %{env | cur_tparams: pmap}

    {decl, decl_needs} =
      collect_needs(fn ->
        ctors =
          ctor_names
          |> Enum.with_index()
          |> Enum.map_join("\n", fn {cname, i} ->
            lays = Map.get(env.fields, {name, cname}, [])
            c = Map.fetch!(env.ctors, {name, cname})
            fields = Enum.map_join(lays, " ", &field_ty(env, &1))
            fields = if fields == "", do: "", else: " " <> fields
            sep = if i == 0, do: "=", else: "|"
            "  #{sep} #{c}#{fields}"
          end)

        ctors = if ctors == "", do: "", else: "\n" <> ctors

        deriving =
          if MapSet.member?(env.no_derive, name) do
            ""
          else
            "\n  deriving (#{q(:p, "Eq")}, #{q(:p, "Show")})"
          end

        "data #{tname}#{ptxt}#{ctors}#{deriving}\n"
      end)

    {inst, inst_needs} =
      collect_needs(fn -> force_instance(env, name, ctor_names, ptxt) end)

    {decl, decl_needs, inst, inst_needs}
  end

  defp field_ty(env, lay) do
    bang = if stream_lay?(lay), do: "~", else: "!"
    bang <> paren_ty(env, lay)
  end

  # One `Muro__Rnf` instance per declared type. A stream field is not
  # walked. A type parameter is constrained only when a forced field
  # mentions it outside a stream or a function. The last recursive field
  # is the tail call. Every other non-codata field is `seq`'d first, in
  # its original order, so an earlier field still aborts first.
  defp force_instance(env, name, ctor_names, ptxt) do
    tname = Map.fetch!(env.type_hs, name)
    pmap = env.cur_tparams

    lays =
      Enum.flat_map(ctor_names, fn cname ->
        Map.get(env.fields, {name, cname}, [])
      end)

    needed =
      lays
      |> Enum.reject(&codata_lay?/1)
      |> Enum.reduce(MapSet.new(), &force_vars/2)
      |> Enum.filter(&Map.has_key?(pmap, &1))
      |> Enum.map(&Map.fetch!(pmap, &1))

    ctx = constraint_text(needed)
    head_ty = if ptxt == "", do: tname, else: "(" <> tname <> ptxt <> ")"
    head = "instance #{ctx}Muro__Rnf #{head_ty} where\n"

    body =
      cond do
        ctor_names == [] ->
          # A bang on a type with no constructors is an inaccessible
          # pattern. `seq` still enters the value.
          "  muro__rnf muro__g0 = #{q(:p, "seq")} muro__g0 ()"

        Enum.any?(lays, &(not codata_lay?(&1))) ->
          Enum.map_join(ctor_names, "\n", fn cname ->
            rnf_equation(env, name, cname)
          end)

        true ->
          "  muro__rnf !_ = ()"
      end

    head <> body <> "\n"
  end

  defp rnf_equation(env, name, cname) do
    c = Map.fetch!(env.ctors, {name, cname})
    lays = Map.get(env.fields, {name, cname}, [])

    cond do
      lays == [] ->
        "  muro__rnf #{c} = ()"

      Enum.all?(lays, &codata_lay?/1) ->
        wilds = Enum.map_join(lays, " ", fn _ -> "_" end)
        "  muro__rnf !(#{c} #{wilds}) = ()"

      true ->
        {pats, calls} = rnf_fields(env, name, lays)

        rhs =
          case calls do
            [one] -> one
            many -> Enum.join(many, " `" <> q(:p, "seq") <> "` ")
          end

        "  muro__rnf (#{c} #{Enum.join(pats, " ")}) = #{rhs}"
    end
  end

  # Non-codata fields in source order, with the last spine-recursive
  # field moved to the end so its `muro__rnf` is in tail position.
  # Backtick `seq` is left-associative, so the last call is the tail call.
  defp rnf_fields(env, type_name, lays) do
    indexed = Enum.with_index(lays)

    rec_last =
      indexed
      |> Enum.filter(fn {lay, _} ->
        not codata_lay?(lay) and spine_rec?(env, type_name, lay)
      end)
      |> List.last()

    rec_i = if rec_last, do: elem(rec_last, 1), else: nil

    order =
      indexed
      |> Enum.reject(fn {lay, _} -> codata_lay?(lay) end)
      |> then(fn fields ->
        case rec_i do
          nil ->
            fields

          i ->
            {last, rest} = Enum.split_with(fields, fn {_, j} -> j == i end)
            rest ++ last
        end
      end)

    pats =
      Enum.map(indexed, fn {lay, i} ->
        if codata_lay?(lay), do: "_", else: "muro__g#{i}"
      end)

    calls = Enum.map(order, fn {_, i} -> "muro__rnf muro__g#{i}" end)
    {pats, calls}
  end

  defp spine_graph(env) do
    Map.new(env.order, fn name ->
      d = Map.get(env.data, name) || %{ctors: []}

      mentioned =
        Enum.reduce(d.ctors, MapSet.new(), fn c, acc ->
          Enum.reduce(Map.get(env.fields, {name, c.name}, []), acc, fn lay, acc ->
            if codata_lay?(lay), do: acc, else: mention_data(lay, acc)
          end)
        end)

      {name, mentioned}
    end)
  end

  defp spine_rec?(env, type_name, lay) do
    graph = Map.get(env, :spine, %{})

    lay
    |> mention_data(MapSet.new())
    |> Enum.any?(fn n -> reaches?(graph, n, type_name, MapSet.new()) end)
  end

  defp mention_data({:stream, _}, acc), do: acc
  defp mention_data({:fn, _, _}, acc), do: acc
  defp mention_data({:data, n}, acc) when is_binary(n), do: MapSet.put(acc, n)

  defp mention_data({:data, n, args}, acc) when is_binary(n) and is_list(args) do
    Enum.reduce(args, MapSet.put(acc, n), &mention_data/2)
  end

  defp mention_data(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &mention_data/2)

  defp mention_data(t, acc) when is_list(t), do: Enum.reduce(t, acc, &mention_data/2)
  defp mention_data(_, acc), do: acc

  defp reaches?(_graph, from, target, _seen) when from == target, do: true

  defp reaches?(graph, from, target, seen) do
    if MapSet.member?(seen, from) do
      false
    else
      seen = MapSet.put(seen, from)
      Enum.any?(Map.get(graph, from, []), fn n -> reaches?(graph, n, target, seen) end)
    end
  end

  defp constraint_text([]), do: ""
  defp constraint_text([one]), do: "Muro__Rnf #{one} => "

  defp constraint_text(many),
    do: "(" <> Enum.map_join(many, ", ", &"Muro__Rnf #{&1}") <> ") => "

  # -- types -----------------------------------------------------------------

  defp hs_ty(_env, :nat), do: q(:nat, "Natural")
  defp hs_ty(_env, :unit), do: "()"
  defp hs_ty(_env, :u8), do: q(:word, "Word8")
  defp hs_ty(_env, :u32), do: q(:word, "Word32")
  defp hs_ty(_env, :u64), do: q(:word, "Word64")
  defp hs_ty(_env, :i64), do: q(:int, "Int64")
  defp hs_ty(_env, :wbool), do: q(:p, "Bool")
  defp hs_ty(_env, :string), do: q(:p, "String")

  defp hs_ty(_env, :slice) do
    need(:bytes)
    "Muro__Bytes"
  end

  defp hs_ty(_env, :empty) do
    need(:empty)
    "Muro__Empty"
  end

  defp hs_ty(env, {:opt, p}) do
    need(:opt)
    "Muro__Opt " <> paren_ty(env, p)
  end

  defp hs_ty(env, {:pair, a, b}) do
    need(:pair)
    "Muro__Pair " <> paren_ty(env, a) <> " " <> paren_ty(env, b)
  end

  defp hs_ty(env, {:stream, a}) do
    need(:stream)
    "Muro__Stream " <> paren_ty(env, a)
  end

  defp hs_ty(env, {:fn, a, b}), do: paren_ty(env, a) <> " -> " <> hs_ty(env, b)
  defp hs_ty(env, {:tparam, x}), do: Map.fetch!(env.cur_tparams, x)
  defp hs_ty(env, {:data, name}), do: hs_ty(env, {:data, name, []})

  defp hs_ty(env, {:data, name, args}) do
    head = Map.get(env.type_hs, name) || refuse("unsupported")
    d = Map.get(env.data, name)
    keep = if d, do: type_positions(d), else: []

    targs =
      keep
      |> Enum.map(fn i -> Enum.at(args, i) end)
      |> Enum.reject(&is_nil/1)
      |> Enum.map(&paren_ty(env, &1))

    Enum.join([head | targs], " ")
  end

  defp hs_ty(_env, other), do: refuse("opaque #{inspect(other)}")

  defp paren_ty(env, lay) do
    s = hs_ty(env, lay)
    if paren_type?(s), do: "(" <> s <> ")", else: s
  end

  defp paren_type?(s), do: String.contains?(s, " ") or String.contains?(s, "->")

  defp stream_lay?({:stream, _}), do: true
  defp stream_lay?(_), do: false

  # Positive codata only. Absence of a layout is not a stream.
  defp codata_lay?({:stream, _}), do: true
  defp codata_lay?(_), do: false

  # Type parameters that a deep force of `lay` has to constrain.
  # A stream is not forced. A function is forced to a value, not entered.
  defp force_vars({:stream, _}, acc), do: acc
  defp force_vars({:fn, _, _}, acc), do: acc
  defp force_vars({:tparam, x}, acc), do: MapSet.put(acc, x)

  defp force_vars(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &force_vars/2)

  defp force_vars(t, acc) when is_list(t), do: Enum.reduce(t, acc, &force_vars/2)
  defp force_vars(_, acc), do: acc

  defp typeable_lay?(_env, :opaque), do: false
  defp typeable_lay?(_env, :abort), do: false
  defp typeable_lay?(_env, :erased), do: false
  defp typeable_lay?(_env, nil), do: false
  defp typeable_lay?(_env, {:tparam, _}), do: true
  defp typeable_lay?(env, {:stream, a}), do: typeable_lay?(env, a)
  defp typeable_lay?(env, {:fn, a, b}), do: typeable_lay?(env, a) and typeable_lay?(env, b)
  defp typeable_lay?(env, {:pair, a, b}), do: typeable_lay?(env, a) and typeable_lay?(env, b)
  defp typeable_lay?(env, {:opt, a}), do: typeable_lay?(env, a)
  defp typeable_lay?(_env, {:data, _}), do: true

  # Value indices are opaque and are not Haskell parameters. A `Type`
  # parameter that is itself opaque has no instance to pick.
  defp typeable_lay?(env, {:data, name, args}) when is_list(args) do
    keep =
      case Map.get(env.data, name) do
        nil -> []
        d -> type_positions(d)
      end

    Enum.all?(keep, fn i ->
      case Enum.at(args, i) do
        nil -> false
        lay -> typeable_lay?(env, lay)
      end
    end)
  end

  defp typeable_lay?(_env, t)
       when t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice, :empty],
       do: true

  defp typeable_lay?(_env, _), do: false

  # `muro__deep` when the instance can be chosen with no extra
  # constraint. A type parameter is a bang: the class would demand
  # `Muro__Rnf a`, and `isJust nothing` would then be ambiguous.
  # A bang still enters `muro__abort` and any other opaque value.
  defp force_pure(env, lay, name) do
    if codata_lay?(lay) or not class_lay?(env, lay) do
      name
    else
      need(:muro__deep)
      "muro__deep #{name}"
    end
  end

  defp class_lay?(env, lay) do
    typeable_lay?(env, lay) and not constraining_tparam?(lay)
  end

  # A parameter under a stream is not forced. A parameter under a
  # function is not a constraint: `Muro__Rnf (a -> b)` has an empty
  # context. Anywhere else, `muro__deep` would need `Muro__Rnf a`.
  defp constraining_tparam?({:tparam, _}), do: true
  defp constraining_tparam?({:stream, _}), do: false
  defp constraining_tparam?({:fn, _, _}), do: false

  defp constraining_tparam?(t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &constraining_tparam?/1)

  defp constraining_tparam?(t) when is_list(t),
    do: Enum.any?(t, &constraining_tparam?/1)

  defp constraining_tparam?(_), do: false

  # -- runs ------------------------------------------------------------------

  # GHC's `-Wunused-top-binds` rejects a top-level binding that is neither
  # exported nor used by a binding that is. A `run internal`, a prelude
  # run pulled in for emit, and a generated step are not exported. The
  # call graph is the one the module actually contains: a library `Nat`
  # operation lowers to a host operator and does not call the helper the
  # source still names, so that helper is not a use. A binding this graph
  # does not reach is omitted. It is still lowered, so a term this backend
  # refuses is still refused when nothing exported reaches it.
  defp runs_source(env) do
    live = live_keys(env)

    case lower_dropped(env, live) do
      {:error, _} = err ->
        err

      :ok ->
        {result, funs_needs} =
          collect_needs(fn ->
            Enum.reduce_while(env.funs, {:ok, [], []}, fn fun, {:ok, srcs, exp} ->
              if MapSet.member?(live, fun_key(fun)) do
                case fun_src(env, fun) do
                  {:ok, src, export?} ->
                    exp =
                      if export?, do: exp ++ [Map.fetch!(env.fun_hs, fun_key(fun))], else: exp

                    {:cont, {:ok, srcs ++ [src], exp}}

                  {:error, _} = err ->
                    {:halt, err}
                end
              else
                {:cont, {:ok, srcs, exp}}
              end
            end)
          end)

        case result do
          {:ok, srcs, exp} -> {:ok, Enum.join(srcs, "\n"), exp, funs_needs}
          err -> err
        end
    end
  end

  defp lower_dropped(env, live) do
    Enum.reduce_while(env.funs, :ok, fn fun, :ok ->
      if MapSet.member?(live, fun_key(fun)) do
        {:cont, :ok}
      else
        {result, _needs} = collect_needs(fn -> fun_src(env, fun) end)

        case result do
          {:ok, _src, _export?} -> {:cont, :ok}
          {:error, _} = err -> {:halt, err}
        end
      end
    end)
  end

  defp live_keys(env) do
    calls = Map.new(env.funs, fn fun -> {fun_key(fun), emitted_calls(env, fun)} end)

    roots =
      for fun <- env.funs,
          not generated?(fun) and Map.get(fun, :export, true) != false,
          do: fun_key(fun)

    close_live(roots, calls, MapSet.new())
  end

  defp close_live([], _calls, acc), do: acc

  defp close_live([key | rest], calls, acc) do
    if MapSet.member?(acc, key) do
      close_live(rest, calls, acc)
    else
      close_live(Map.get(calls, key, []) ++ rest, calls, MapSet.put(acc, key))
    end
  end

  # A pinned library operation's emitted body names no muro function.
  # `NatPrim.op_of/2` is the same pin `nat_body/3` lowers.
  defp emitted_calls(env, fun) do
    if not generated?(fun) and match?({:ok, _}, NatPrim.op_of(fun.name, env.book)) do
      []
    else
      calls_in(env, fun.body)
    end
  end

  defp calls_in(env, tm), do: calls_in(env, tm, [])

  defp calls_in(env, {:call, name, args}, acc) when is_binary(name) do
    acc = if Map.has_key?(env.fun_by, name), do: [name | acc], else: acc
    Enum.reduce(args, acc, &calls_in(env, &1, &2))
  end

  defp calls_in(env, {:stream, seed, caps, step}, acc) do
    acc = add_step(env, step, acc)
    acc = calls_in(env, seed, acc)
    Enum.reduce(caps, acc, fn {_name, tm}, acc -> calls_in(env, tm, acc) end)
  end

  defp calls_in(env, {:bfold, step, caps, z, s}, acc) do
    acc = add_step(env, step, acc)
    acc = Enum.reduce(caps, acc, fn {_name, tm}, acc -> calls_in(env, tm, acc) end)
    acc = calls_in(env, z, acc)
    calls_in(env, s, acc)
  end

  defp calls_in(env, tm, acc) when is_tuple(tm) do
    Enum.reduce(Tuple.to_list(tm), acc, &calls_in(env, &1, &2))
  end

  defp calls_in(env, tm, acc) when is_list(tm), do: Enum.reduce(tm, acc, &calls_in(env, &1, &2))
  defp calls_in(_env, _tm, acc), do: acc

  # A stream or fold step is the generated function when one was split
  # out, and the source function otherwise. `lower_stream/4` looks up
  # the same two keys, in this order.
  defp add_step(env, step, acc) do
    cond do
      Map.has_key?(env.fun_by, {:gen, step}) -> [{:gen, step} | acc]
      is_binary(step) and Map.has_key?(env.fun_by, step) -> [step | acc]
      true -> acc
    end
  end

  defp fun_src(env, fun) do
    globals = env.globals
    {param_lays, ret, tpnames} = fun_type(env, fun)
    # One supply for the whole function, including lambdas. Resetting
    # between the parameters and the body would reuse `muro__g0` and
    # shadow the parameter (`-Wname-shadowing`).
    reset_supply()

    {pats, locals, wraps, falls} =
      Enum.reduce(Enum.with_index(fun.params), {[], %{}, [], []}, fn {p, i},
                                                                     {pats, locals, wraps, falls} ->
        name = IR.param_name(p)
        lay = Enum.at(param_lays, i, IR.param_lay(p))
        used? = uses?(fun.body, name)

        {pat, _hs, locals, wrap, fall} =
          bind_param(env, locals, globals, name, lay, IR.param_grade(p), used?)

        {pats ++ [pat], locals, wraps ++ wrap, falls ++ fall}
      end)

    {tpmap, _} = claim_tvarmap(tpnames)
    env = %{env | locals: locals, erased: MapSet.new(), fun: fun.name, cur_tparams: tpmap, tmp: 0}

    try do
      body =
        case nat_body(env, fun, locals) do
          {:ok, src} -> src
          :error -> lower(env, fun.body, ret)
        end

      body =
        Enum.reduce(Enum.reverse(wraps), body, fn wrap, acc ->
          open_wrap(env, wrap, acc)
        end)

      body = close_ret(ret, body)
      lname = Map.fetch!(env.fun_hs, fun_key(fun))
      # No `Muro__Rnf` context. The class is applied only where
      # `class_lay?/2` is true, so the signature stays unambiguous.
      sig =
        if env.linear do
          linear_sig(env, fun.params, param_lays, ret, falls)
        else
          hs_ty(env, arrow_ty(param_lays, ret))
        end

      note =
        falls
        |> Enum.map_join("\n", fn name ->
          "-- muro__linear_fallback: #{name} is Many because an unused linear binder is not a GHC use"
        end)

      note = if note == "", do: "", else: note <> "\n"
      eq = if pats == [], do: lname, else: lname <> " " <> Enum.join(pats, " ")
      export? = not generated?(fun) and Map.get(fun, :export, true) != false
      {:ok, "#{note}#{lname} :: #{sig}\n#{eq} = #{body}\n", export?}
    catch
      {:haskell_refuse, kind} -> {:error, fun_error(env, fun, kind)}
      {:haskell_f32, op} -> {:error, haskell_f32_error(env, fun, op)}
    end
  end

  # The closure IR erases a type parameter, so `List A` arrives as
  # `{:data, "List", [:opaque]}` and a parameter of type `A` arrives as
  # `:opaque`. The source type still names `A`. Signatures and the
  # layouts of this function's own parameters use that type. A generated
  # step has no source type; its IR layouts are already instantiated.
  # `Empty` is also stored as `:opaque`. A `matchEmpty` scrutinee is a
  # `let` of that layout whose body is `:abort`, so that parameter is
  # `Muro__Empty` rather than an unknown type.
  defp fun_type(env, fun) do
    case decl_type(env, fun) do
      {:ok, lays, ret, names} -> {lays, ret, names}
      :error -> {generated_lays(fun), fun.ret, ir_tparams(fun)}
    end
  end

  defp generated_lays(fun) do
    Enum.map(fun.params, fn p ->
      lay = IR.param_lay(p)
      name = IR.param_name(p)
      if lay == :opaque and empty_scrutinee?(fun.body, name), do: :empty, else: lay
    end)
  end

  defp empty_scrutinee?({:let, _, _, _, {:var, n}, :abort}, name) when n == name, do: true

  defp empty_scrutinee?(tm, name) when is_tuple(tm),
    do: tm |> Tuple.to_list() |> Enum.any?(&empty_scrutinee?(&1, name))

  defp empty_scrutinee?(tm, name) when is_list(tm),
    do: Enum.any?(tm, &empty_scrutinee?(&1, name))

  defp empty_scrutinee?(_, _), do: false

  defp decl_type(env, fun) do
    if generated?(fun) do
      :error
    else
      case Enum.find(env.book, fn d ->
             Map.get(d, :name) == fun.name and Map.get(d, :mode) == :run
           end) do
        nil ->
          :error

        %{type: ty} ->
          {lays, ret, names} = split_arrow(env, ty, MapSet.new(), [])
          {:ok, lays, ret, names}

        _ ->
          :error
      end
    end
  end

  defp split_arrow(env, {:pi, q, a, x, b}, tp, names) do
    if q == :erased or IR.erased_qty?(q) do
      tp = if type_type?(a) and is_binary(x), do: MapSet.put(tp, x), else: tp
      names = if type_type?(a) and is_binary(x) and x not in names, do: names ++ [x], else: names
      split_arrow(env, b, tp, names)
    else
      {params, ret, names} = split_arrow(env, b, tp, names)
      {[src_lay(env, a, tp) | params], ret, names}
    end
  end

  defp split_arrow(env, {:ann, t, _}, tp, names), do: split_arrow(env, t, tp, names)

  defp split_arrow(env, ty, tp, names), do: {[], src_lay(env, ty, tp), names}

  defp src_lay(env, {:pi, q, a, x, b}, tp) do
    if q == :erased or IR.erased_qty?(q) do
      tp = if type_type?(a) and is_binary(x), do: MapSet.put(tp, x), else: tp
      src_lay(env, b, tp)
    else
      {:fn, src_lay(env, a, tp), src_lay(env, b, tp)}
    end
  end

  defp src_lay(env, t, tp), do: ast_lay(env, t, tp)

  defp arrow_ty(lays, ret) do
    Enum.reduce(Enum.reverse(lays), ret, fn lay, acc -> {:fn, lay, acc} end)
  end

  # Right-associative, same parentheses as `hs_ty` of an arrow. A linear
  # binder that fell back to Many uses an ordinary arrow.
  defp linear_sig(env, params, lays, ret, falls) do
    fallen = MapSet.new(falls)

    Enum.zip(params, lays)
    |> Enum.reverse()
    |> Enum.reduce(hs_ty(env, ret), fn {param, lay}, acc ->
      arrow =
        if IR.param_grade(param) == :linear and IR.param_name(param) not in fallen do
          " %1 -> "
        else
          " -> "
        end

      paren_ty(env, lay) <> arrow <> acc
    end)
  end

  defp ir_tparams(fun) do
    lays = [fun.ret | Enum.map(fun.params, &IR.param_lay/1)]
    Enum.reduce(lays, [], &collect_tparams/2)
  end

  defp collect_tparams({:tparam, x}, acc), do: if(x in acc, do: acc, else: acc ++ [x])

  defp collect_tparams(t, acc) when is_tuple(t),
    do: Enum.reduce(Tuple.to_list(t), acc, &collect_tparams/2)

  defp collect_tparams(t, acc) when is_list(t), do: Enum.reduce(t, acc, &collect_tparams/2)
  defp collect_tparams(_, acc), do: acc

  defp claim_tvarmap(names) do
    Enum.map_reduce(names, MapSet.new(), fn name, used ->
      {hs, used} = claim(tvar_base(name), used)
      {{name, hs}, used}
    end)
    |> then(fn {pairs, used} -> {Map.new(pairs), used} end)
  end

  # A bang forces weak head normal form on entry, including a stream
  # constructor. A non-codata binding is then `muro__deep`'d so pair
  # fields, option payloads, and string spines match Eval. An unused
  # argument is still forced: Eval evaluates every argument.
  defp bind_param(env, locals, globals, name, lay, grade, used?) do
    if env.linear and grade == :linear do
      bind_linear(locals, globals, name, lay, used?)
    else
      {pat, hs, locals, wrap} = bind_param_many(locals, globals, name, lay, used?)
      {pat, hs, locals, wrap, []}
    end
  end

  # A `%1` binder is not banged. `let !` and `seq` are not linear on GHC
  # 9.6, and a wildcard does not count as a use, so an unused linear
  # binder falls back to the ordinary bang. The use itself is a `case`
  # on `muro__deepL` wrapped around the body.
  defp bind_linear(locals, globals, name, lay, used?) do
    if used? do
      {hs, locals} = claim_local(locals, globals, name, lay)
      tmp = fresh_binder()
      {tmp, hs, locals, [{:lin, tmp, hs, lay}], []}
    else
      {pat, hs, locals, wrap} = bind_param_many(locals, globals, name, lay, false)
      {pat, hs, locals, wrap, [name]}
    end
  end

  defp bind_param_many(locals, globals, name, lay, used?) do
    cond do
      codata_lay?(lay) and not used? ->
        {"!_", "_", locals, []}

      codata_lay?(lay) ->
        {hs, locals} = claim_local(locals, globals, name, lay)
        {"!" <> hs, hs, locals, []}

      not used? ->
        tmp = fresh_binder()
        locals = Map.put(locals, tmp, %{hs: tmp, lay: lay})
        {"!" <> tmp, "_", locals, [{tmp, "_", lay}]}

      true ->
        {hs, locals} = claim_local(locals, globals, name, lay)
        tmp = fresh_binder()
        {"!" <> tmp, hs, locals, [{tmp, hs, lay}]}
    end
  end

  defp claim_local(locals, globals, name, lay) do
    used = MapSet.union(globals, MapSet.new(Enum.map(locals, fn {_k, %{hs: hs}} -> hs end)))
    {hs, _} = claim(value_base(name), used)
    {hs, Map.put(locals, name, %{hs: hs, lay: lay})}
  end

  defp open_wrap(env, {:lin, tmp, hs, lay}, body), do: open_linear(env, lay, hs, tmp, body)

  defp open_wrap(env, {tmp, hs, lay}, body), do: open_named(env, lay, hs, tmp, body)

  defp open_linear(env, lay, hs, tmp, body) do
    scrut =
      if codata_lay?(lay) or not class_lay?(env, lay) do
        tmp
      else
        need(:muro__deepL)
        "muro__deepL #{tmp}"
      end

    "(case #{scrut} of #{hs} -> #{body})"
  end

  defp open_named(env, lay, "_", tmp, body) do
    "(let !_ = #{force_pure(env, lay, tmp)} in #{body})"
  end

  defp open_named(env, lay, hs, tmp, body) do
    "(let !#{hs} = #{force_pure(env, lay, tmp)} in #{body})"
  end

  defp close_ret(:string, body) do
    need(:muro__deep)
    "(muro__deep #{wrap(body)})"
  end

  defp close_ret(_, body), do: body

  defp nat_body(env, fun, locals) do
    if generated?(fun) do
      :error
    else
      case NatPrim.op_of(fun.name, env.book) do
        {:ok, op} -> {:ok, nat_prim(env, op, fun, locals)}
        :error -> :error
      end
    end
  end

  defp nat_prim(env, op, fun, locals) do
    names = Enum.map(fun.params, &local_hs(locals, IR.param_name(&1)))

    case {op, names} do
      {:pred, [x]} ->
        "(case #{x} of 0 -> 0; _ -> (#{x} #{q(:p, "-")} 1))"

      {:plus, [x, y]} ->
        "(#{x} #{q(:p, "+")} #{y})"

      {:max, [x, y]} ->
        "(if #{x} #{q(:p, ">=")} #{y} then #{x} else #{y})"

      {:min, [x, y]} ->
        "(if #{x} #{q(:p, "<=")} #{y} then #{x} else #{y})"

      {:minus, [x, y]} ->
        "(if #{x} #{q(:p, ">=")} #{y} then (#{x} #{q(:p, "-")} #{y}) else 0)"

      {:times, [x, y]} ->
        "(#{x} #{q(:p, "*")} #{y})"

      {:quot, [x, y]} ->
        "(if #{y} #{q(:p, "==")} 0 then 0 else #{q(:p, "quot")} #{x} #{y})"

      {:rem, [x, y]} ->
        "(if #{y} #{q(:p, "==")} 0 then 0 else #{q(:p, "rem")} #{x} #{y})"

      {:compare, [x, y]} ->
        lt = Map.get(env.ctors, {"Ordering", "lt"}) || refuse("unsupported")
        eq = Map.get(env.ctors, {"Ordering", "eq"}) || refuse("unsupported")
        gt = Map.get(env.ctors, {"Ordering", "gt"}) || refuse("unsupported")

        "(case () of _ | #{x} #{q(:p, "<")} #{y} -> #{lt}; _ | #{x} #{q(:p, "==")} #{y} -> #{eq}; _ -> #{gt})"

      _ ->
        refuse("unsupported")
    end
  end

  defp local_hs(locals, name) do
    case Map.fetch(locals, name) do
      {:ok, %{hs: hs}} -> hs
      :error -> refuse("unsupported")
    end
  end

  defp fun_error(env, fun, kind) do
    located(fun_decl(env, fun), "haskell: #{kind} in #{fun.name}")
  end

  defp haskell_f32_error(env, fun, op) do
    located(fun_decl(env, fun), Muro.Emit.F32Refuse.line(:haskell, {fun.name, op}))
  end

  defp fun_decl(env, fun) do
    Enum.find(env.book, fn d ->
      Map.get(d, :name) == fun.name and Map.get(d, :mode) == :run
    end) || %{file: env.path}
  end

  defp located(decl, msg) do
    file = Map.get(decl, :file)
    loc = Map.get(decl, :loc)

    prefix =
      case {file, loc} do
        {f, {line, col}} when is_binary(f) and is_integer(line) and is_integer(col) ->
          "#{f}:#{line}:#{col}: "

        {_, {line, col}} when is_integer(line) and is_integer(col) ->
          "#{line}:#{col}: "

        {f, _} when is_binary(f) ->
          "#{f}: "

        _ ->
          ""
      end

    prefix <> msg
  end

  defp refuse(kind), do: throw({:haskell_refuse, kind})

  # -- terms -----------------------------------------------------------------

  defp lower(env, tm, expect) do
    case tm do
      :ze ->
        "0"

      {:nat, n} when is_integer(n) and n >= 0 ->
        Integer.to_string(n)

      {:su, u} ->
        case nat_lit(u) do
          {:ok, n} -> Integer.to_string(n + 1)
          :error -> parens(lower(env, u, :nat)) <> " " <> q(:p, "+") <> " 1"
        end

      :tt ->
        "()"

      :abort ->
        use_helper(:muro__abort)

      {:var, name} ->
        cond do
          MapSet.member?(env.erased, name) -> refuse("erased")
          Map.has_key?(env.locals, name) -> env.locals[name].hs
          true -> refuse("unsupported")
        end

      {:call, name, args} ->
        case Map.fetch(env.fun_hs, name) do
          {:ok, lname} -> app(env, lname, args)
          :error -> refuse("unsupported")
        end

      {:con, "Atom", name, []} ->
        Map.get(env.ctors, {"Atom", name}) || refuse("unsupported")

      {:con, dname, cname, args} ->
        case Map.fetch(env.ctors, {dname, cname}) do
          {:ok, c} -> app_lays(env, c, args, field_lays(env, dname, cname, args))
          :error -> refuse("unsupported")
        end

      {:pair, a, b} ->
        pair_expr(env, a, b)

      {:let, name, :erased, _g, _v, body} ->
        lower(%{env | erased: MapSet.put(env.erased, name)}, body, expect)

      {:let, name, lay, g, val, body} ->
        # `matchEmpty` is a let whose scrutinee layout is `Empty`. The
        # closure image records that layout as `:opaque`, and the body
        # is `:abort`. The value is not an unknown term.
        if body != :abort, do: lay_ok!(lay), else: :ok
        bind_let(env, name, lay, g, val, body, expect)

      {:letp, a, b, e, body} ->
        lower_letp(env, a, b, e, body, expect)

      {:match, scrut, kind, arms} ->
        lower_match(env, scrut, kind, arms, expect)

      {:match, scrut, arms} when is_list(arms) ->
        lower_match(env, scrut, infer_kind(env, scrut, arms), arms, expect)

      {:wrd, k, op, args} ->
        lower_wrd(env, k, op, args, expect)

      {:f32, op, _} ->
        throw({:haskell_f32, Muro.Emit.F32Refuse.op_name(op)})

      {:str, bin} when is_binary(bin) ->
        if String.valid?(bin), do: string_lit(bin), else: refuse("unsupported")

      {:scat, a, b} ->
        need(:muro__deep)

        "(muro__deep (" <>
          arg(env, a, :string) <> " " <> q(:p, "++") <> " " <> arg(env, b, :string) <> "))"

      {:slen, a} ->
        "(" <>
          q(:p, "fromIntegral") <>
          " (" <>
          q(:p, "length") <> " " <> arg(env, a, :string) <> ") :: " <> q(:nat, "Natural") <> ")"

      {:seq, a, b} ->
        "(" <> arg(env, a, :string) <> " " <> q(:p, "==") <> " " <> arg(env, b, :string) <> ")"

      {:sbytes, a} ->
        use_helper(:muro__utf8) <> " " <> arg(env, a, :string)

      {:byt, bin} when is_binary(bin) ->
        bytes_lit(bin)

      {:bcat, a, b} ->
        use_helper(:muro__bcat) <> " " <> arg(env, a, :slice) <> " " <> arg(env, b, :slice)

      {:blen, a} ->
        use_helper(:muro__blen) <> " " <> arg(env, a, :slice)

      {:beq, a, b} ->
        "(" <> arg(env, a, :slice) <> " " <> q(:p, "==") <> " " <> arg(env, b, :slice) <> ")"

      {:bsub, s, off, len} ->
        use_helper(:muro__bsub) <>
          " " <> arg(env, s, :slice) <> " " <> arg(env, off, :u64) <> " " <> arg(env, len, :u64)

      {:bget, s, i} ->
        use_helper(:muro__bget) <> " " <> arg(env, s, :slice) <> " " <> arg(env, i, :u64)

      {:btil, s, b} ->
        use_helper(:muro__btil) <> " " <> arg(env, s, :slice) <> " " <> arg(env, b, :u8)

      {:baft, s, b} ->
        use_helper(:muro__baft) <> " " <> arg(env, s, :slice) <> " " <> arg(env, b, :u8)

      {:bunc, s} ->
        lower_bunc(env, s)

      {:bfold, step, caps, z, s} ->
        lower_bfold(env, step, caps, z, s)

      {:stream, seed, caps, step} ->
        lower_stream(env, seed, caps, step)

      {:uncons, s} ->
        lower_uncons(env, s)

      {:lam, x, lay, g, body} ->
        lay_ok!(lay)
        lower_lam(env, x, lay, g, body, expect)

      {:appv, f, a} ->
        arg(env, f, nil) <> " " <> arg(env, a, nil)

      {:loop, _, _, _, _, _, _, _, _} ->
        refuse("unsupported")

      {:inout, _, _} ->
        refuse("host")

      _ ->
        refuse("unsupported")
    end
  end

  defp lay_ok!(lay) do
    case lay_problem(lay) do
      nil -> :ok
      kind -> refuse(kind)
    end
  end

  defp nat_lit(:ze), do: {:ok, 0}
  defp nat_lit({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}

  defp nat_lit({:su, t}) do
    case nat_lit(t) do
      {:ok, n} -> {:ok, n + 1}
      :error -> :error
    end
  end

  defp nat_lit(_), do: :error

  # A call bangs its parameters, so the force can sit in the argument.
  # A constructor cannot: a lazy field (`~`) does not enter its argument,
  # and Eval has already forced that argument.
  defp app(env, head, args), do: place_args(env, head, args, [], :inside)

  defp app_lays(env, head, args, lays), do: place_args(env, head, args, lays, :outside)

  defp place_args(_env, head, [], _lays, _place), do: head

  defp place_args(env, head, args, lays, place) do
    parts =
      Enum.map(Enum.with_index(args), fn {tm, i} ->
        lay = Enum.at(lays, i)
        known = lay || lay_of(env, tm)
        {known, lower(env, tm, lay)}
      end)

    case place do
      :outside ->
        hoist(env, parts, fn names -> head <> " " <> Enum.join(names, " ") end)

      :inside ->
        bits = Enum.map(parts, fn {lay, expr} -> bind_inside(env, lay, expr) end)
        head <> " " <> Enum.join(bits, " ")
    end
  end

  defp arg(env, tm, expect) do
    s = lower(env, tm, expect)
    wrap(s)
  end

  defp wrap(s) do
    if atomic?(s), do: s, else: "(" <> s <> ")"
  end

  defp parens(s), do: "(" <> s <> ")"

  defp atomic?(s) do
    s =~ ~r/^[A-Za-z_][A-Za-z0-9_']*$/ or
      s =~ ~r/^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+$/ or
      s =~ ~r/^[0-9]+$/ or s == "()" or
      (String.starts_with?(s, "\"") and not String.contains?(s, "\n"))
  end

  defp pair_expr(env, a, b) do
    la = lay_of(env, a)
    lb = lay_of(env, b)
    ea = lower(env, a, la)
    eb = lower(env, b, lb)
    # Fields of `Muro__Pair` are lazy, so a bang inside an argument would
    # wait until the field is read. Eval forces both halves as the pair
    # is built. The bindings are outside the constructor.
    hoist(env, [{la, ea}, {lb, eb}], fn [x, y] -> "Muro__Pair #{x} #{y}" end)
  end

  # `let !` around an expression that will be stored in a lazy field or
  # returned. The bang runs when the whole expression is demanded.
  defp hoist(env, parts, build) do
    {names, prefix} =
      Enum.reduce(parts, {[], ""}, fn {lay, expr}, {names, prefix} ->
        {name, pre} = hoist_one(env, lay, expr)
        {names ++ [name], prefix <> pre}
      end)

    "(" <> prefix <> build.(names) <> ")"
  end

  defp hoist_one(env, lay, expr) do
    src = fresh_binder()
    forced = force_pure(env, lay, src)

    if forced == src do
      {src, "let !#{src} = #{wrap(expr)} in "}
    else
      out = fresh_binder()
      {out, "let !#{src} = #{wrap(expr)} in let !#{out} = #{forced} in "}
    end
  end

  # Force inside a strict parameter. The callee's bang enters it.
  defp bind_inside(env, lay, expr) do
    src = fresh_binder()
    forced = force_pure(env, lay, src)
    text = "(let !#{src} = #{wrap(expr)} in #{forced})"
    if atomic?(text), do: text, else: parens(text)
  end

  defp bind_let(env, name, lay, grade, val, body, expect) do
    cond do
      # An unused Unit let comes from `:munit`. Pattern-matching `()` forces
      # the scrutinee strictly and consumes a `%1` linear `Unit` binder once
      # under GHC `LinearTypes` while still accepting unrestricted values.
      env.linear and lay == :unit and not uses?(body, name) ->
        "(case #{wrap(lower(env, val, lay))} of () -> #{lower(env, body, expect)})"

      env.linear and grade == :linear ->
        bind_let_linear(env, name, lay, val, body, expect)

      true ->
        bind_let_many(env, name, lay, val, body, expect)
    end
  end

  # GHC 9.6 has no linear `let`. A `case` on the right-hand side uses it
  # once. When that side is unrestricted, the bound name is still Many:
  # the cross-check is the `%1` parameter, not the let.
  defp bind_let_linear(env, name, lay, val, body, expect) do
    if uses?(body, name) do
      v = lower(env, val, lay)
      {hs, locals} = claim_local(env.locals, env.globals, name, lay)

      env2 = %{
        env
        | locals: locals,
          erased: MapSet.delete(env.erased, name)
      }

      inner = lower(env2, body, expect)

      scrut =
        if codata_lay?(lay) or not class_lay?(env, lay) do
          wrap(v)
        else
          need(:muro__deepL)
          "muro__deepL " <> wrap(v)
        end

      "(case #{scrut} of #{hs} -> #{inner})"
    else
      inner = bind_let_many(env, name, lay, val, body, expect)

      "({- muro__linear_fallback: #{name} is Many because an unused linear binder is not a GHC use -} #{inner})"
    end
  end

  defp bind_let_many(env, name, lay, val, body, expect) do
    used? = uses?(body, name)
    v = lower(env, val, lay)
    tmp = fresh_binder()
    forced = force_pure(env, lay, tmp)

    if not used? do
      "(let !#{tmp} = #{wrap(v)} in let !_ = #{forced} in #{lower(env, body, expect)})"
    else
      {hs, locals} = claim_local(env.locals, env.globals, name, lay)

      env2 = %{
        env
        | locals: locals,
          erased: MapSet.delete(env.erased, name)
      }

      inner = lower(env2, body, expect)
      "(let !#{tmp} = #{wrap(v)} in let !#{hs} = #{forced} in #{inner})"
    end
  end

  defp lower_letp(env, a, b, e, body, expect) do
    {la, lb} =
      case lay_of(env, e) do
        {:pair, x, y} -> {x, y}
        _ -> {:opaque, :opaque}
      end

    ev = arg(env, e, {:pair, la, lb})
    ua = uses?(body, a)
    ub = uses?(body, b)
    {ha, locals} = if ua, do: claim_local(env.locals, env.globals, a, la), else: {"_", env.locals}
    {hb, locals} = if ub, do: claim_local(locals, env.globals, b, lb), else: {"_", locals}

    env2 = %{
      env
      | locals: locals,
        erased: env.erased |> MapSet.delete(a) |> MapSet.delete(b)
    }

    {pa, inner_a} = opened_pat(env2, la, ha, "a")
    {pb, inner_b} = opened_pat(env2, lb, hb, "b")
    inner = lower(env2, body, expect)
    "(let !(Muro__Pair #{pa} #{pb}) = #{ev} in #{inner_a}#{inner_b}#{inner})"
  end

  defp wild("_"), do: "_"
  defp wild(name), do: name

  # Pattern piece and a prefix that forces the component under the pair
  # `let`. A stream component stays a lazy variable. Every other component
  # is banged and, when its type is known, passed to `muro__deep`.
  defp opened_pat(env, lay, name, _tag) do
    cond do
      codata_lay?(lay) ->
        {wild(name), ""}

      true ->
        tmp = fresh_binder()
        bound = if name == "_", do: "_", else: name
        {"!" <> tmp, "let !#{bound} = #{force_pure(env, lay, tmp)} in "}
    end
  end

  defp lower_lam(env, x, lay, grade, body, expect) do
    ret =
      case expect do
        {:fn, _, r} -> r
        _ -> nil
      end

    used? = uses?(body, x)

    {pat, _hs, locals, wrap, falls} =
      bind_param(env, env.locals, env.globals, x, lay, grade, used?)

    env2 = %{env | locals: locals, erased: MapSet.delete(env.erased, x)}
    inner = lower(env2, body, ret)

    inner =
      Enum.reduce(wrap, inner, fn w, acc ->
        open_wrap(env2, w, acc)
      end)

    src = "(\\ " <> pat <> " -> " <> inner <> ")"

    src =
      case falls do
        [] ->
          src

        _ ->
          "({- muro__linear_fallback: unused linear binder is not a GHC use -} " <> src <> ")"
      end

    if env.linear and grade == :linear and falls == [] do
      case expect do
        {:fn, _, r} ->
          "(" <> src <> " :: " <> paren_ty(env, lay) <> " %1 -> " <> hs_ty(env, r) <> ")"

        _ ->
          src
      end
    else
      src
    end
  end

  # Eval forces the captures and the seed when the stream is built, and
  # does not run the step until `uncons`. The helper returns a
  # `Muro__Stream` whose first step is a lazy binding. Captures are
  # forced here, before that thunk is built. A banged helper argument
  # would not force a partial application, so the force is a `let`.
  defp lower_stream(env, seed, caps, step) do
    key = Map.get(env.fun_hs, {:gen, step}) || Map.get(env.fun_hs, step) || refuse("unsupported")
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step) || refuse("unsupported")
    elem = stream_elem(fun)
    lazy? = lazy_head?(elem)
    erased? = length(fun.params) != length(caps) + 1

    helper =
      cond do
        erased? and lazy? -> :muro__streamEL
        erased? -> :muro__streamE
        lazy? -> :muro__streamL
        true -> :muro__stream
      end

    hname = use_helper(helper)

    cap_parts =
      Enum.map(caps, fn {_n, t} ->
        lay = lay_of(env, t)
        {lay, lower(env, t, lay)}
      end)

    if erased? do
      hoist(env, cap_parts, fn names ->
        hname <> " " <> wrap(apply_step(key, names))
      end)
    else
      slay = seed_lay(fun)
      seed_expr = lower(env, seed, slay)

      hoist(env, cap_parts ++ [{slay, seed_expr}], fn names ->
        {cnames, [sname]} = Enum.split(names, length(cap_parts))
        hname <> " " <> wrap(apply_step(key, cnames)) <> " " <> sname
      end)
    end
  end

  defp apply_step(key, []), do: key
  defp apply_step(key, names), do: key <> " " <> Enum.join(names, " ")

  defp stream_elem(fun) do
    case fun.ret do
      {:pair, elem, _} -> elem
      _ -> refuse("stream")
    end
  end

  defp seed_lay(fun) do
    case List.last(fun.params) do
      nil -> nil
      p -> IR.param_lay(p)
    end
  end

  defp lower_uncons(env, s) do
    elem =
      case lay_of(env, s) do
        {:stream, e} -> e
        _ -> :opaque
      end

    h = fresh_binder()
    t = fresh_binder()
    hpat = if codata_lay?(elem), do: h, else: "!" <> h

    "(case " <>
      arg(env, s, {:stream, elem}) <>
      " of Muro__Stream " <> hpat <> " " <> t <> " -> Muro__Pair " <> h <> " " <> t <> ")"
  end

  defp lower_bunc(env, s) do
    tname = Map.get(env.type_hs, "Maybe") || refuse("unsupported")
    just = Map.get(env.ctors, {"Maybe", "just"}) || refuse("unsupported")
    nothing = Map.get(env.ctors, {"Maybe", "nothing"}) || refuse("unsupported")
    sv = arg(env, s, :slice)
    b = fresh_binder()
    rest = fresh_binder()

    "(case #{sv} of { Muro__BytesNil -> #{nothing}; Muro__BytesCons #{b} #{rest} -> #{just} (Muro__Pair #{b} #{rest}) })"
    |> then(fn txt ->
      _ = tname
      txt
    end)
  end

  defp lower_bfold(env, step, caps, z, s) do
    key = Map.get(env.fun_hs, {:gen, step}) || Map.get(env.fun_hs, step) || refuse("unsupported")
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step) || refuse("unsupported")
    zlay = fun.ret

    cap_txt = Enum.map_join(caps, " ", fn {_n, t} -> arg(env, t, nil) end)
    f = if cap_txt == "", do: key, else: parens(key <> " " <> cap_txt)

    use_helper(:muro__bfold) <>
      " " <> wrap(f) <> " " <> arg(env, z, zlay) <> " " <> arg(env, s, :slice)
  end

  defp lower_match(env, scrut, kind, arms, expect) do
    slay = kind_lay(env, kind, scrut)
    sv = lower(env, scrut, slay)

    {env, scr, opened} =
      if atomic?(sv) do
        {env, sv, "("}
      else
        src = fresh_binder()
        forced = force_pure(env, slay, src)
        env = put_local(env, src, src, slay)

        if forced == src do
          {env, src, "(let !#{src} = #{wrap(sv)} in "}
        else
          out = fresh_binder()

          {put_local(env, out, out, slay), out,
           "(let !#{src} = #{wrap(sv)} in let !#{out} = #{forced} in "}
        end
      end

    arms_txt =
      case kind do
        :nat ->
          zarm = find_arm(arms, "zero") || refuse("unsupported")
          sarm = find_arm(arms, "suc") || refuse("unsupported")
          z = plain_arm(env, zarm, expect)
          s = suc_arm(env, scr, sarm, expect)
          "0 -> #{z}; _ -> #{s}"

        :wbool ->
          t = find_arm(arms, "wtrue") || refuse("unsupported")
          f = find_arm(arms, "wfalse") || refuse("unsupported")

          "#{q(:p, "True")} -> #{plain_arm(env, t, expect)}; #{q(:p, "False")} -> #{plain_arm(env, f, expect)}"

        {:opt, pay} ->
          some = find_arm(arms, "wsome") || refuse("unsupported")
          none = find_arm(arms, "wnone") || refuse("unsupported")
          {spat, sbody} = ctor_arm(env, opt_binds(some, pay), some, expect)
          spat = if spat == "", do: "", else: " " <> spat
          "Muro__Some#{spat} -> #{sbody}; Muro__None -> #{plain_arm(env, none, expect)}"

        :atom ->
          Enum.map_join(arms, "; ", fn {:arm, a, _, _} = arm ->
            c = Map.get(env.ctors, {"Atom", a}) || refuse("unsupported")
            "#{c} -> #{plain_arm(env, arm, expect)}"
          end)

        :unit ->
          "() -> #{plain_arm(env, hd(arms), expect)}"

        {:data, dname} ->
          data_arms(env, dname, scrut, arms, expect)

        {:data, dname, _} ->
          data_arms(env, dname, scrut, arms, expect)

        _ ->
          refuse("unsupported")
      end

    # Explicit braces. A nested case is an argument, and the layout rule
    # would close the outer case at the inner arms' column.
    opened <> "case " <> scr <> " of { " <> arms_txt <> " }" <> ")"
  end

  defp kind_lay(_env, :nat, _s), do: :nat
  defp kind_lay(_env, :wbool, _s), do: :wbool
  defp kind_lay(_env, {:opt, p}, _s), do: {:opt, p}
  defp kind_lay(_env, :unit, _s), do: :unit
  defp kind_lay(_env, :atom, _s), do: {:data, "Atom"}
  defp kind_lay(_env, {:data, n}, s), do: lay_of_or(s, {:data, n})
  defp kind_lay(_env, {:data, n, args}, _s), do: {:data, n, args}
  defp kind_lay(env, _, s), do: lay_of(env, s)

  defp lay_of_or(_s, fallback), do: fallback

  defp put_local(env, src, hs, lay) do
    %{env | locals: Map.put(env.locals, src, %{hs: hs, lay: lay})}
  end

  defp plain_arm(env, {:arm, _, _, body}, expect), do: arm_expr(env, body, expect)

  defp suc_arm(env, scr, {:arm, _, [name], body}, expect) do
    if uses?(body, name) do
      {hs, locals} = claim_local(env.locals, env.globals, name, :nat)
      env = %{env | locals: locals}
      "(let !#{hs} = (#{scr} #{q(:p, "-")} 1) in #{arm_expr(env, body, expect)})"
    else
      arm_expr(env, body, expect)
    end
  end

  defp suc_arm(env, _scr, arm, expect), do: plain_arm(env, arm, expect)

  defp opt_binds({:arm, _, binders, _}, pay) do
    case binders do
      [name] -> [{name, pay}]
      _ -> []
    end
  end

  defp data_arms(env, dname, scrut, arms, expect) do
    subst = type_subst(env, dname, lay_of(env, scrut))

    Enum.map_join(arms, "; ", fn {:arm, cname, binders, _} = arm ->
      c = Map.get(env.ctors, {dname, cname}) || refuse("unsupported")

      lays =
        env.fields
        |> Map.get({dname, cname}, [])
        |> Enum.map(&subst_lay(&1, subst))

      binds =
        lays
        |> Enum.zip(pad_binders(binders, length(lays)))
        |> Enum.map(fn {lay, b} -> {b, lay} end)

      {pat, body} = ctor_arm(env, binds, arm, expect)
      pat = if pat == "", do: "", else: " " <> pat
      "#{c}#{pat} -> #{body}"
    end)
  end

  defp pad_binders(binders, n) when length(binders) >= n, do: Enum.take(binders, n)
  defp pad_binders(binders, n), do: binders ++ List.duplicate("_", n - length(binders))

  # `{pattern, body}`. Binders are `{source name, layout}` in field order.
  # A non-codata binder is forced, used or not. Eval already evaluated
  # the constructor argument.
  defp ctor_arm(env, binds, {:arm, _, _, body}, expect) do
    {env, pats, pres} =
      Enum.reduce(binds, {env, [], []}, fn {src, lay}, {env, pats, pres} ->
        cond do
          codata_lay?(lay) and not uses?(body, src) ->
            {env, pats ++ ["_"], pres}

          codata_lay?(lay) ->
            {hs, locals} = claim_local(env.locals, env.globals, src, lay)
            {%{env | locals: locals}, pats ++ [hs], pres}

          true ->
            {hs, locals} =
              if uses?(body, src) do
                claim_local(env.locals, env.globals, src, lay)
              else
                {"_", env.locals}
              end

            env = if hs == "_", do: env, else: %{env | locals: locals}
            tmp = fresh_binder()
            bound = if hs == "_", do: "_", else: hs
            prefix = "let !#{bound} = #{force_pure(env, lay, tmp)} in "
            {env, pats ++ ["!" <> tmp], pres ++ [prefix]}
        end
      end)

    text = Enum.join(pres) <> arm_expr(env, body, expect)
    {Enum.join(pats, " "), text}
  end

  # A branch the checker skipped (its index cannot match the scrutinee)
  # may be a placeholder of the wrong runtime type, often `0`. Erasing
  # the index makes that placeholder visible to Haskell, so it becomes
  # the polymorphic abort instead of an ill-typed term. A layout of
  # `:opaque` is not a conflict: the term is emitted and typechecked.
  defp arm_expr(env, body, expect) do
    if branch_conflict?(lay_of(env, body), expect) do
      use_helper(:muro__abort)
    else
      lower(env, body, expect)
    end
  end

  defp branch_conflict?(_, nil), do: false
  defp branch_conflict?(:opaque, _), do: false
  defp branch_conflict?(_, :opaque), do: false
  defp branch_conflict?(a, a), do: false

  defp branch_conflict?(a, b) do
    (ground_lay?(a) and ground_lay?(b) and a != b) or
      (ground_lay?(a) and shaped_lay?(b)) or
      (shaped_lay?(a) and ground_lay?(b)) or
      data_clash?(a, b)
  end

  defp ground_lay?(t), do: t in [:nat, :unit, :u8, :u32, :u64, :i64, :wbool, :string, :slice]

  defp shaped_lay?({:tparam, _}), do: true
  defp shaped_lay?({:data, _}), do: true
  defp shaped_lay?({:data, _, _}), do: true
  defp shaped_lay?({:pair, _, _}), do: true
  defp shaped_lay?({:opt, _}), do: true
  defp shaped_lay?({:stream, _}), do: true
  defp shaped_lay?({:fn, _, _}), do: true
  defp shaped_lay?(_), do: false

  defp data_clash?({:data, n}, {:data, m}) when n != m, do: true
  defp data_clash?({:data, n, _}, {:data, m}) when n != m, do: true
  defp data_clash?({:data, n}, {:data, m, _}) when n != m, do: true
  defp data_clash?({:data, n, _}, {:data, m, _}) when n != m, do: true
  defp data_clash?({:tparam, _}, {:data, _}), do: true
  defp data_clash?({:tparam, _}, {:data, _, _}), do: true
  defp data_clash?({:data, _}, {:tparam, _}), do: true
  defp data_clash?({:data, _, _}, {:tparam, _}), do: true
  defp data_clash?(_, _), do: false

  defp find_arm(arms, name), do: Enum.find(arms, &match?({:arm, ^name, _, _}, &1))

  defp infer_kind(_env, _scrut, arms) do
    tags = Enum.map(arms, fn {:arm, t, _, _} -> t end)

    cond do
      "zero" in tags and "suc" in tags -> :nat
      "wtrue" in tags and "wfalse" in tags -> :wbool
      "wsome" in tags and "wnone" in tags -> {:opt, :opaque}
      tags == ["tt"] -> :unit
      true -> refuse("unsupported")
    end
  end

  # -- words -----------------------------------------------------------------

  defp lower_wrd(env, k, op, args, expect) do
    a = fn i, lay -> arg(env, Enum.at(args, i), lay) end

    case op do
      {:lit, lk, n} ->
        word_lit(lk, n)

      {:of, wk} ->
        case nat_lit(hd(args)) do
          {:ok, n} -> word_lit(wk, Muro.Word.of(wk, n))
          :error -> of_name(wk) <> " " <> a.(0, :nat)
        end

      :ton ->
        ton_name(k) <> " " <> a.(0, k)

      {:cast, ck} ->
        src = lay_of(env, hd(args))
        of_name(ck) <> " (" <> ton_of(src) <> " " <> a.(0, src) <> ")"

      true ->
        q(:p, "True")

      false ->
        q(:p, "False")

      :some ->
        some_expr(env, hd(args), expect)

      :none ->
        none_expr(env, expect)

      op when op in [:and, :or, :xor, :not] and k == :wbool ->
        bool_op(env, op, args)

      :add ->
        "(" <> a.(0, k) <> " " <> q(:p, "+") <> " " <> a.(1, k) <> ")"

      :sub ->
        "(" <> a.(0, k) <> " " <> q(:p, "-") <> " " <> a.(1, k) <> ")"

      :mul ->
        "(" <> a.(0, k) <> " " <> q(:p, "*") <> " " <> a.(1, k) <> ")"

      :and ->
        "(" <> a.(0, k) <> " " <> q(:bits, ".&.") <> " " <> a.(1, k) <> ")"

      :or ->
        "(" <> a.(0, k) <> " " <> q(:bits, ".|.") <> " " <> a.(1, k) <> ")"

      :xor ->
        "(" <> q(:bits, "xor") <> " " <> a.(0, k) <> " " <> a.(1, k) <> ")"

      :not ->
        "(" <> q(:bits, "complement") <> " " <> a.(0, k) <> ")"

      :eq ->
        "(" <> a.(0, k) <> " " <> q(:p, "==") <> " " <> a.(1, k) <> ")"

      :lt ->
        "(" <> a.(0, k) <> " " <> q(:p, "<") <> " " <> a.(1, k) <> ")"

      :le ->
        "(" <> a.(0, k) <> " " <> q(:p, "<=") <> " " <> a.(1, k) <> ")"

      :shl ->
        shl_name(k) <> " " <> a.(0, k) <> " " <> a.(1, :nat)

      :shr ->
        shr_name(k) <> " " <> a.(0, k) <> " " <> a.(1, :nat)

      :cadd ->
        cname("cadd", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :csub ->
        cname("csub", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :cmul ->
        cname("cmul", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :div ->
        cname("div", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      :rem ->
        cname("rem", k) <> " " <> a.(0, k) <> " " <> a.(1, k)

      _ ->
        refuse("unsupported")
    end
  end

  defp word_lit(:i64, n) when n >= @half do
    "(" <> q(:p, "fromInteger") <> " (#{n - @u64}) :: " <> q(:int, "Int64") <> ")"
  end

  defp word_lit(:i64, n), do: "(#{n} :: " <> q(:int, "Int64") <> ")"
  defp word_lit(:u8, n), do: "(#{n} :: " <> q(:word, "Word8") <> ")"
  defp word_lit(:u32, n), do: "(#{n} :: " <> q(:word, "Word32") <> ")"
  defp word_lit(:u64, n), do: "(#{n} :: " <> q(:word, "Word64") <> ")"

  defp kind_tag(:u8), do: "U8"
  defp kind_tag(:u32), do: "U32"
  defp kind_tag(:u64), do: "U64"
  defp kind_tag(:i64), do: "I64"

  defp of_name(k), do: use_helper(:"muro__of#{kind_tag(k)}")
  defp ton_name(k), do: use_helper(:"muro__ton#{kind_tag(k)}")
  defp shl_name(k), do: use_helper(:"muro__shl#{kind_tag(k)}")
  defp shr_name(k), do: use_helper(:"muro__shr#{kind_tag(k)}")
  defp cname(op, k), do: use_helper(:"muro__#{op}#{kind_tag(k)}")

  defp ton_of(k) when k in [:u8, :u32, :u64, :i64], do: ton_name(k)
  defp ton_of(_), do: refuse("unsupported")

  defp some_expr(env, arg, expect) do
    lay =
      case expect do
        {:opt, p} -> p
        _ -> lay_of(env, arg)
      end

    bit = lower(env, arg, lay)
    # `Muro__Some` stores its payload lazily. Eval forces the payload
    # before the option exists.
    hoist(env, [{lay, bit}], fn [name] -> "Muro__Some " <> name end)
  end

  defp none_expr(env, {:opt, p}) when p != :opaque do
    "(Muro__None :: Muro__Opt " <> paren_ty(env, p) <> ")"
  end

  defp none_expr(_env, _), do: "Muro__None"

  defp bool_op(env, :not, [a]) do
    x = fresh_binder()
    "(let !#{x} = #{arg(env, a, :wbool)} in #{q(:p, "not")} #{x})"
  end

  defp bool_op(env, :and, [a, b]) do
    x = fresh_binder()
    y = fresh_binder()

    "(let !#{x} = #{arg(env, a, :wbool)} in let !#{y} = #{arg(env, b, :wbool)} in if #{x} then #{y} else #{q(:p, "False")})"
  end

  defp bool_op(env, :or, [a, b]) do
    x = fresh_binder()
    y = fresh_binder()

    "(let !#{x} = #{arg(env, a, :wbool)} in let !#{y} = #{arg(env, b, :wbool)} in if #{x} then #{q(:p, "True")} else #{y})"
  end

  defp bool_op(env, :xor, [a, b]) do
    x = fresh_binder()
    y = fresh_binder()

    "(let !#{x} = #{arg(env, a, :wbool)} in let !#{y} = #{arg(env, b, :wbool)} in if #{x} then #{q(:p, "not")} #{y} else #{y})"
  end

  # -- layouts of terms ------------------------------------------------------

  defp lay_of(_env, :ze), do: :nat
  defp lay_of(_env, {:nat, n}) when is_integer(n) and n >= 0, do: :nat
  defp lay_of(_env, {:su, _}), do: :nat
  defp lay_of(_env, :tt), do: :unit
  defp lay_of(_env, :abort), do: :abort

  defp lay_of(env, {:var, name}) do
    case Map.fetch(env.locals, name) do
      {:ok, %{lay: lay}} -> lay
      :error -> :opaque
    end
  end

  defp lay_of(env, {:call, name, _}) do
    case Map.get(env.fun_by, name) do
      %{ret: ret} -> ret
      _ -> :opaque
    end
  end

  defp lay_of(env, {:con, dname, cname, args}) do
    fields = Map.get(env.fields, {dname, cname}, [])
    subst = unify_fields(env, fields, args, %{})
    {:data, dname, spine_of(env, dname, subst)}
  end

  defp lay_of(env, {:pair, a, b}), do: {:pair, lay_of(env, a), lay_of(env, b)}
  defp lay_of(env, {:lam, _, lay, _, body}), do: {:fn, lay, lay_of(env, body)}

  defp lay_of(env, {:appv, f, _}) do
    case lay_of(env, f) do
      {:fn, _, r} -> r
      _ -> :opaque
    end
  end

  defp lay_of(env, {:let, _, :erased, _, _, body}), do: lay_of(env, body)

  defp lay_of(env, {:let, name, lay, _, _, body}),
    do: lay_of(put_local(env, name, name, lay), body)

  defp lay_of(env, {:match, scrut, kind, arms}) when is_list(arms) do
    arms
    |> Enum.map(fn {:arm, _, binders, body} ->
      env2 = Enum.reduce(binders, env, &put_local(&2, &1, &1, :opaque))
      _ = {scrut, kind}
      lay_of(env2, body)
    end)
    |> join_lays()
  end

  defp lay_of(env, {:match, scrut, arms}) when is_list(arms),
    do: lay_of(env, {:match, scrut, :opaque, arms})

  defp lay_of(_env, {:wrd, k, op, _}), do: wrd_lay(k, op)
  defp lay_of(_env, {:str, _}), do: :string
  defp lay_of(_env, {:scat, _, _}), do: :string
  defp lay_of(_env, {:slen, _}), do: :nat
  defp lay_of(_env, {:seq, _, _}), do: :wbool
  defp lay_of(_env, {:sbytes, _}), do: :slice
  defp lay_of(_env, {:byt, _}), do: :slice
  defp lay_of(_env, {:bcat, _, _}), do: :slice
  defp lay_of(_env, {:blen, _}), do: :u64
  defp lay_of(_env, {:beq, _, _}), do: :wbool
  defp lay_of(_env, {:bsub, _, _, _}), do: :slice
  defp lay_of(_env, {:bget, _, _}), do: {:opt, :u8}
  defp lay_of(_env, {:btil, _, _}), do: :slice
  defp lay_of(_env, {:baft, _, _}), do: :slice
  defp lay_of(_env, {:bunc, _}), do: :opaque

  defp lay_of(env, {:stream, _, _, step}) do
    fun = Map.get(env.fun_by, {:gen, step}) || Map.get(env.fun_by, step)

    case fun do
      %{ret: {:pair, elem, _}} -> {:stream, elem}
      _ -> {:stream, :opaque}
    end
  end

  defp lay_of(env, {:uncons, s}) do
    case lay_of(env, s) do
      {:stream, e} -> {:pair, e, {:stream, e}}
      _ -> {:pair, :opaque, {:stream, :opaque}}
    end
  end

  defp lay_of(_env, _), do: :opaque

  defp join_lays(lays) do
    known = Enum.reject(lays, &(&1 in [:abort, :opaque, nil]))

    cond do
      known == [] and Enum.any?(lays, &(&1 == :abort)) -> :abort
      known == [] -> :opaque
      Enum.all?(known, &(&1 == hd(known))) -> hd(known)
      true -> :opaque
    end
  end

  defp join_lay(a, a), do: a
  defp join_lay(:opaque, b), do: b
  defp join_lay(a, :opaque), do: a
  defp join_lay(:abort, b), do: b
  defp join_lay(a, :abort), do: a
  defp join_lay(_, _), do: :opaque

  # Rebuild the full parameter-and-index spine of a constructor application
  # by unifying field layouts with the argument terms. A value parameter
  # and a value index stay opaque. A missed `Type` parameter stays opaque
  # and is still forced.
  defp spine_of(env, dname, subst) do
    case Map.get(env.data, dname) do
      nil ->
        []

      d ->
        params =
          Enum.map(Map.get(d, :params, []), fn {_q, x, a} ->
            if type_type?(a), do: Map.get(subst, x, :opaque), else: :opaque
          end)

        params ++ List.duplicate(:opaque, length(Map.get(d, :indices, [])))
    end
  end

  defp unify_fields(env, fields, args, acc) do
    fields
    |> Enum.zip(args)
    |> Enum.reduce(acc, fn {lay, term}, acc -> unify_term(env, lay, term, acc) end)
  end

  defp unify_term(env, {:tparam, x}, term, acc) do
    got = lay_of(env, term)
    Map.update(acc, x, got, &join_lay(&1, got))
  end

  defp unify_term(env, {:pair, a, b}, {:pair, c, d}, acc),
    do: unify_term(env, b, d, unify_term(env, a, c, acc))

  defp unify_term(env, {:opt, a}, {:wrd, _, :some, [t]}, acc),
    do: unify_term(env, a, t, acc)

  defp unify_term(env, {:data, n, params}, {:con, n2, cname, args}, acc) when n == n2 do
    fields = Map.get(env.fields, {n, cname}, [])
    acc = unify_fields(env, fields, args, acc)

    params
    |> Enum.zip(spine_of(env, n, acc))
    |> Enum.reduce(acc, fn
      {{:tparam, x}, lay}, acc -> Map.put_new(acc, x, lay)
      _, acc -> acc
    end)
  end

  defp unify_term(_env, _lay, _term, acc), do: acc

  defp wrd_lay(k, {:lit, _, _}), do: word_kind(k)
  defp wrd_lay(_k, {:of, wk}), do: word_kind(wk)
  defp wrd_lay(_k, :ton), do: :nat
  defp wrd_lay(_k, {:cast, ck}), do: word_kind(ck)
  defp wrd_lay(_k, true), do: :wbool
  defp wrd_lay(_k, false), do: :wbool
  defp wrd_lay(k, :some), do: {:opt, word_kind(k)}
  defp wrd_lay(_k, :none), do: {:opt, :opaque}
  defp wrd_lay(_k, op) when op in [:eq, :lt, :le, :and, :or, :xor, :not], do: :wbool
  defp wrd_lay(k, op) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, word_kind(k)}
  defp wrd_lay(k, _), do: word_kind(k)

  defp word_kind(k) when k in [:u8, :u32, :u64, :i64, :wbool], do: k
  defp word_kind(_), do: :opaque

  # A stream head stays lazy only when it is positively a stream.
  defp lazy_head?(elem), do: codata_lay?(elem)

  # -- use --------------------------------------------------------------------

  defp uses?(tm, name), do: uses?(tm, name, MapSet.new())
  defp uses?({:var, n}, name, bound), do: n == name and not MapSet.member?(bound, n)

  defp uses?({:lam, n, _, _, b}, name, bound), do: uses?(b, name, MapSet.put(bound, n))

  defp uses?({:let, n, :erased, _, _, b}, name, bound), do: uses?(b, name, MapSet.put(bound, n))

  defp uses?({:let, n, _, _, v, b}, name, bound) do
    uses?(v, name, bound) or uses?(b, name, MapSet.put(bound, n))
  end

  defp uses?({:letp, a, b, e, body}, name, bound) do
    uses?(e, name, bound) or uses?(body, name, bound |> MapSet.put(a) |> MapSet.put(b))
  end

  defp uses?({:arm, _, binders, body}, name, bound) do
    uses?(body, name, Enum.reduce(binders, bound, &MapSet.put(&2, &1)))
  end

  defp uses?(t, name, bound) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&uses?(&1, name, bound))
  end

  defp uses?(t, name, bound) when is_list(t), do: Enum.any?(t, &uses?(&1, name, bound))
  defp uses?(_, _, _), do: false

  # Field layouts of this constructor application. A type parameter is
  # replaced by the layout unified from the argument, so a `String` element
  # is forced as a string and an `abort` is entered by a bang.
  defp field_lays(env, dname, cname, args) do
    fields = Map.get(env.fields, {dname, cname}, [])
    subst = unify_fields(env, fields, args, %{})
    Enum.map(fields, &subst_lay(&1, subst))
  end

  defp subst_lay({:tparam, x}, subst), do: Map.get(subst, x, {:tparam, x})
  defp subst_lay({:pair, a, b}, subst), do: {:pair, subst_lay(a, subst), subst_lay(b, subst)}
  defp subst_lay({:stream, a}, subst), do: {:stream, subst_lay(a, subst)}
  defp subst_lay({:opt, a}, subst), do: {:opt, subst_lay(a, subst)}
  defp subst_lay({:fn, a, b}, subst), do: {:fn, subst_lay(a, subst), subst_lay(b, subst)}
  defp subst_lay({:data, n, args}, subst), do: {:data, n, Enum.map(args, &subst_lay(&1, subst))}
  defp subst_lay(other, _subst), do: other

  defp type_subst(env, dname, scrut_lay) do
    d = Map.get(env.data, dname)
    if d == nil, do: %{}, else: type_subst_of(d, scrut_lay)
  end

  defp type_subst_of(d, scrut_lay) do
    params = type_params(d)
    positions = type_positions(d)

    args =
      case scrut_lay do
        {:data, _, xs} when is_list(xs) -> xs
        _ -> []
      end

    params
    |> Enum.zip(positions)
    |> Map.new(fn {name, i} -> {name, Enum.at(args, i, :opaque)} end)
  end

  defp string_lit(bin) do
    body =
      bin
      |> String.codepoints()
      |> Enum.map_join(fn
        "\\" -> "\\\\"
        "\"" -> "\\\""
        "\n" -> "\\n"
        "\r" -> "\\r"
        "\t" -> "\\t"
        <<c::utf8>> = ch when c >= 0x20 and c != 0x7F -> ch
        <<c::utf8>> -> "\\x" <> String.pad_leading(Integer.to_string(c, 16), 2, "0") <> "\\&"
      end)

    "\"" <> body <> "\""
  end

  defp bytes_lit("") do
    need(:bytes)
    "Muro__BytesNil"
  end

  defp bytes_lit(bin) do
    octets =
      bin
      |> :binary.bin_to_list()
      |> Enum.map_join(", ", &"(#{&1} :: #{q(:word, "Word8")})")

    use_helper(:muro__pack) <> " [#{octets}]"
  end

  # -- file -------------------------------------------------------------------

  defp source(%{linear: true} = image, path), do: source_ext(image, path)
  defp source(%{session: %{}} = image, path), do: source_ext(image, path)

  defp source(image, path) do
    env = image.env
    kept = MapSet.union(image.data_needs, image.funs_needs)
    closed = close_needs(kept)
    # Instances are dead code until something calls `muro__rnf`. That
    # call is `muro__deep`, whose dependency pulls `:rnf` into `closed`.
    # Their needs count only when the fragment is kept.
    {instances, closed} =
      if has?(closed, :rnf) do
        {image.instances, close_needs(MapSet.union(kept, image.inst_needs))}
      else
        {"", closed}
      end

    exports = export_list(env, image.exported, closed)
    runtime = runtime_text(closed)
    helpers = helper_text(closed)
    chunk = runtime <> image.data <> "\n" <> instances <> helpers <> image.funs
    imports = import_text(closed)
    mod = module_name(path)
    version = muro_version()

    """
    -- Code generated by muro #{version}. DO NOT EDIT.
    --
    -- Forcing matches evaluation. A value that is not a stream is forced
    -- where the evaluator would force it, including when its layout is
    -- unknown. `Muro__Rnf` reduces it in place, and `muro__deep` returns
    -- that value. The last recursive field is a tail call. A stream stays
    -- lazy only when the layout is positively a stream, and building a
    -- stream does not run its first step. Pair and option fields are lazy
    -- so a stream can sit in them, and the class walks those fields.
    --
    -- Affinity stays with the muro checker. This module does not use
    -- LinearTypes: a GHC linear argument is used exactly once, and muro's
    -- affine grade means at most once.
    {-# LANGUAGE Safe, NoImplicitPrelude, BangPatterns, StrictData, NoGeneralizedNewtypeDeriving #-}
    module #{mod}#{exports} where
    #{imports}
    #{chunk}
    """
  end

  # A session module adds DataKinds and TypeFamilies. UndecidableInstances
  # is only the one-step dual unfold of a recursive session. LinearTypes
  # is only the opt-in cross-check. Safe stays on.
  defp source_ext(image, path) do
    env = image.env
    session = image.session

    kept =
      [image.data_needs, image.funs_needs, image.session_needs, image.pay_needs, image.deep_needs]
      |> Enum.reduce(MapSet.new(), &MapSet.union/2)

    closed0 = close_needs(kept)

    {instances, closed} =
      if has?(closed0, :rnf) do
        {image.instances, close_needs(MapSet.union(closed0, image.inst_needs))}
      else
        {"", closed0}
      end

    extra =
      if session, do: session.exports, else: []

    exports = export_list(env, image.exported, closed, extra)
    runtime = runtime_text(closed)
    helpers = helper_text(closed)
    session_pre = if session, do: session.pre, else: ""

    chunk =
      runtime <>
        image.deep_ground <>
        session_pre <>
        image.data <>
        "\n" <>
        image.pay <>
        instances <>
        image.deep_user <>
        helpers <>
        image.funs

    imports = import_text(closed)
    imports = if session, do: imports <> session_import_text(), else: imports
    mod = module_name(path)
    version = muro_version()

    """
    -- Code generated by muro #{version}. DO NOT EDIT.
    --
    #{header_body(image.linear)}
    #{language_line(image)}
    module #{mod}#{exports} where
    #{imports}
    #{chunk}
    """
  end

  defp header_body(true) do
    """
    -- Forcing matches evaluation. A value that is not a stream is forced
    -- where the evaluator would force it, including when its layout is
    -- unknown. `Muro__Rnf` reduces it in place, and `muro__deep` returns
    -- that value. The last recursive field is a tail call. A stream stays
    -- lazy only when the layout is positively a stream, and building a
    -- stream does not run its first step. Pair and option fields are lazy
    -- so a stream can sit in them, and the class walks those fields.
    --
    -- Affinity stays with the muro checker. `--haskell-linear` is a
    -- separate cross-check: a binder graded linear is a `%1` arrow, and
    -- an affine or graded binder stays an ordinary arrow. GHC linear
    -- means exactly once. Muro affine means at most once. A linear force
    -- is a `case` on `muro__deepL`, because `seq` and a bang pattern are
    -- not linear uses on GHC 9.6. A linear `String` is forced to weak
    -- head normal form: `(:)` is unrestricted, so a constructor match on
    -- it is not a use of that string.
    """
    |> String.trim_trailing()
  end

  defp header_body(false) do
    """
    -- Forcing matches evaluation. A value that is not a stream is forced
    -- where the evaluator would force it, including when its layout is
    -- unknown. `Muro__Rnf` reduces it in place, and `muro__deep` returns
    -- that value. The last recursive field is a tail call. A stream stays
    -- lazy only when the layout is positively a stream, and building a
    -- stream does not run its first step. Pair and option fields are lazy
    -- so a stream can sit in them, and the class walks those fields.
    --
    -- Affinity stays with the muro checker. This module does not use
    -- LinearTypes: a GHC linear argument is used exactly once, and muro's
    -- affine grade means at most once.
    """
    |> String.trim_trailing()
  end

  defp language_line(image) do
    exts = [
      "Safe",
      "NoImplicitPrelude",
      "BangPatterns",
      "StrictData",
      "NoGeneralizedNewtypeDeriving"
    ]

    exts =
      if image.session,
        do: exts ++ ["DataKinds", "TypeFamilies"],
        else: exts

    exts =
      if image.session && image.session.undecidable,
        do: exts ++ ["UndecidableInstances"],
        else: exts

    exts = if image.linear, do: exts ++ ["LinearTypes"], else: exts
    "{-# LANGUAGE #{Enum.join(exts, ", ")} #-}"
  end

  defp session_import_text do
    """
    import qualified Data.Kind as MuroKind
    import qualified GHC.TypeLits as MuroSym
    import qualified Data.IORef as MuroRef
    import qualified Data.Proxy as MuroPx
    """
  end

  defp muro_version do
    case Application.spec(:muro, :vsn) do
      nil -> "0"
      v -> to_string(v)
    end
  end

  defp export_list(env, exported_funs, closed, extra \\ []) do
    data_exports =
      Enum.map(env.order, fn name ->
        t = Map.fetch!(env.type_hs, name)
        d = Map.fetch!(env.data, name)
        cs = Enum.map(d.ctors, &Map.fetch!(env.ctors, {name, &1.name}))
        export_type(t, cs)
      end)

    atom =
      if env.atoms == [] do
        []
      else
        t = Map.fetch!(env.type_hs, "Atom")
        cs = Enum.map(env.atoms, &Map.fetch!(env.ctors, {"Atom", &1}))
        [export_type(t, cs)]
      end

    runtime =
      [
        {:pair, "Muro__Pair(Muro__Pair)"},
        {:opt, "Muro__Opt(Muro__Some, Muro__None)"},
        {:stream, "Muro__Stream(Muro__Stream)"},
        {:bytes, "Muro__Bytes(Muro__BytesNil, Muro__BytesCons)"}
      ]
      |> Enum.filter(fn {atom, _} -> MapSet.member?(closed, atom) end)
      |> Enum.map(fn {_, row} -> row end)

    empty =
      if MapSet.member?(closed, :empty),
        do: ["Muro__Empty(Muro__Empty)"],
        else: []

    rows = atom ++ data_exports ++ runtime ++ empty ++ extra ++ exported_funs

    text =
      case rows do
        [] -> " ()"
        _ -> "\n  ( " <> Enum.join(rows, "\n  , ") <> "\n  )"
      end

    text
  end

  defp export_type(t, []), do: t
  defp export_type(t, cs), do: t <> "(" <> Enum.join(cs, ", ") <> ")"

  defp import_text(closed) do
    rows =
      @qual_imports
      |> Enum.filter(fn {atom, _} -> MapSet.member?(closed, atom) end)
      |> Enum.map(fn {_, row} -> row end)

    case rows do
      [] -> ""
      _ -> Enum.join(rows, "\n") <> "\n"
    end
  end

  defp runtime_text(closed) do
    parts = []
    parts = if has?(closed, :rnf), do: parts ++ [rnf_class()], else: parts
    parts = if has?(closed, :empty), do: parts ++ [empty_text(closed)], else: parts
    parts = if has?(closed, :pair), do: parts ++ [pair_text(closed)], else: parts
    parts = if has?(closed, :opt), do: parts ++ [opt_text(closed)], else: parts
    parts = if has?(closed, :stream), do: parts ++ [stream_text(closed)], else: parts
    parts = if has?(closed, :bytes), do: parts ++ [bytes_text(closed)], else: parts
    Enum.join(parts, "\n")
  end

  defp has?(closed, atom), do: MapSet.member?(closed, atom)

  # Ground instances. Container instances sit with the data they walk.
  # A stream instance stops at the constructor: the head and the tail
  # stay lazy. Bytes walks its strict spine in tail position.
  defp rnf_class do
    """
    class Muro__Rnf a where
      muro__rnf :: a -> ()

    instance Muro__Rnf MuroNat.Natural where
      muro__rnf !_ = ()

    instance Muro__Rnf () where
      muro__rnf !_ = ()

    instance Muro__Rnf MuroP.Bool where
      muro__rnf !_ = ()

    instance Muro__Rnf MuroP.String where
      muro__rnf muro__g0 = MuroP.seq (MuroP.length muro__g0) ()

    instance Muro__Rnf MuroWord.Word8 where
      muro__rnf !_ = ()

    instance Muro__Rnf MuroWord.Word32 where
      muro__rnf !_ = ()

    instance Muro__Rnf MuroWord.Word64 where
      muro__rnf !_ = ()

    instance Muro__Rnf MuroInt.Int64 where
      muro__rnf !_ = ()

    instance Muro__Rnf (a -> b) where
      muro__rnf !_ = ()
    """
  end

  defp empty_text(closed) do
    inst =
      if has?(closed, :rnf) do
        """

        instance Muro__Rnf Muro__Empty where
          muro__rnf !_ = ()
        """
      else
        ""
      end

    "data Muro__Empty = Muro__Empty" <> inst <> "\n"
  end

  defp pair_text(closed) do
    inst =
      if has?(closed, :rnf) do
        """
        instance (Muro__Rnf a, Muro__Rnf b) => Muro__Rnf (Muro__Pair a b) where
          muro__rnf (Muro__Pair muro__g0 muro__g1) =
            muro__rnf muro__g0 `MuroP.seq` muro__rnf muro__g1
        """
      else
        ""
      end

    """
    data Muro__Pair a b = Muro__Pair ~a ~b
      deriving (MuroP.Eq, MuroP.Show)
    #{inst}
    """
  end

  defp opt_text(closed) do
    inst =
      if has?(closed, :rnf) do
        """
        instance Muro__Rnf a => Muro__Rnf (Muro__Opt a) where
          muro__rnf Muro__None = ()
          muro__rnf (Muro__Some muro__g0) = muro__rnf muro__g0
        """
      else
        ""
      end

    """
    data Muro__Opt a = Muro__None | Muro__Some ~a
      deriving (MuroP.Eq, MuroP.Show)
    #{inst}
    """
  end

  defp stream_text(closed) do
    inst =
      if has?(closed, :rnf) do
        """
        instance Muro__Rnf (Muro__Stream a) where
          muro__rnf !_ = ()
        """
      else
        ""
      end

    """
    data Muro__Stream a = Muro__Stream ~a ~(Muro__Stream a)
    #{inst}
    """
  end

  defp bytes_text(closed) do
    inst =
      if has?(closed, :rnf) do
        """
        instance Muro__Rnf Muro__Bytes where
          muro__rnf Muro__BytesNil = ()
          muro__rnf (Muro__BytesCons muro__g0 muro__g1) =
            muro__rnf muro__g0 `MuroP.seq` muro__rnf muro__g1
        """
      else
        ""
      end

    """
    data Muro__Bytes = Muro__BytesNil | Muro__BytesCons !MuroWord.Word8 !Muro__Bytes
      deriving (MuroP.Eq, MuroP.Show)
    #{inst}
    """
  end

  defp helper_text(closed) do
    helper_chunks()
    |> Enum.filter(fn {atom, _} -> has?(closed, atom) end)
    |> Enum.map_join("\n", fn {_, src} -> String.trim_trailing(src) end)
    |> case do
      "" -> ""
      text -> text <> "\n"
    end
  end

  defp helper_names do
    Enum.map(helper_chunks(), fn {atom, _} -> Atom.to_string(atom) end) ++
      ["muro__blengo", "muro__bdrop", "muro__btake", "muro__utf8go", "muro__utf8cp"]
  end

  defp close_needs(set) do
    deps = helper_deps()

    grown =
      Enum.reduce(set, set, fn atom, acc ->
        Enum.reduce(Map.get(deps, atom, []), acc, &MapSet.put(&2, &1))
      end)

    if MapSet.equal?(grown, set), do: set, else: close_needs(grown)
  end

  defp helper_deps do
    base = %{
      muro__deep: [:rnf],
      muro__utf8: [:muro__deep, :bytes],
      muro__stream: [:pair, :stream],
      muro__streamL: [:pair, :stream],
      muro__streamE: [:pair, :stream],
      muro__streamEL: [:pair, :stream],
      muro__pack: [:bytes],
      muro__bcat: [:bytes],
      muro__blen: [:bytes],
      muro__bsub: [:bytes, :opt],
      muro__bget: [:bytes, :opt],
      muro__btil: [:bytes],
      muro__baft: [:bytes],
      muro__bfold: [:bytes]
    }

    structural =
      Enum.reduce(["U8", "U32", "U64", "I64"], base, fn tag, acc ->
        Enum.reduce(["cadd", "csub", "cmul", "div", "rem"], acc, fn op, acc ->
          Map.put(acc, :"muro__#{op}#{tag}", [:opt])
        end)
      end)

    merge_qual_deps(structural)
  end

  # Qualifiers in helper and runtime templates are dependencies of
  # those atoms. They are not recovered by searching the finished module.
  defp merge_qual_deps(base) do
    sources =
      helper_chunks() ++
        [
          {:rnf, rnf_class()},
          {:pair, pair_text(MapSet.new([:pair, :rnf]))},
          {:opt, opt_text(MapSet.new([:opt, :rnf]))},
          {:bytes, bytes_text(MapSet.new([:bytes, :rnf, :opt]))},
          {:empty, empty_text(MapSet.new([:empty, :rnf]))},
          {:stream, stream_text(MapSet.new([:stream, :rnf]))}
        ]

    Enum.reduce(sources, base, fn {atom, src}, acc ->
      quals = quals_in(src)
      Map.update(acc, atom, quals, fn deps -> Enum.uniq(deps ++ quals) end)
    end)
  end

  defp quals_in(src) do
    Enum.flat_map(@qual_alias, fn {_key, {atom, alias}} ->
      if String.contains?(src, alias <> "."), do: [atom], else: []
    end)
  end

  defp helper_chunks do
    fixed() ++ word_chunks()
  end

  defp fixed do
    [
      {:muro__abort,
       """
       muro__abort :: a
       muro__abort = muro__abort
       """},
      {:muro__deep,
       """
       muro__deep :: Muro__Rnf a => a -> a
       muro__deep muro__g0 = muro__rnf muro__g0 `MuroP.seq` muro__g0
       """},
      {:muro__stream,
       """
       muro__stream :: (s -> Muro__Pair a s) -> s -> Muro__Stream a
       muro__stream muro__g0 !muro__g1 = Muro__Stream muro__g2 muro__g3
         where
           Muro__Pair muro__g4 muro__g5 = muro__g0 muro__g1
           muro__g2 = MuroP.seq muro__g4 muro__g4
           muro__g3 = muro__g6 muro__g5
           muro__g6 !muro__g7 =
             let Muro__Pair muro__g8 muro__g9 = muro__g0 muro__g7
                 muro__g10 = MuroP.seq muro__g8 muro__g8
             in Muro__Stream muro__g10 (muro__g6 muro__g9)
       """},
      {:muro__streamL,
       """
       muro__streamL :: (s -> Muro__Pair a s) -> s -> Muro__Stream a
       muro__streamL muro__g0 !muro__g1 = Muro__Stream muro__g2 muro__g3
         where
           Muro__Pair muro__g2 muro__g4 = muro__g0 muro__g1
           muro__g3 = muro__g5 muro__g4
           muro__g5 !muro__g6 =
             let Muro__Pair muro__g7 muro__g8 = muro__g0 muro__g6
             in Muro__Stream muro__g7 (muro__g5 muro__g8)
       """},
      {:muro__streamE,
       """
       muro__streamE :: Muro__Pair a s -> Muro__Stream a
       muro__streamE muro__g0 = Muro__Stream muro__g1 muro__g2
         where
           Muro__Pair muro__g3 _ = muro__g0
           muro__g1 = MuroP.seq muro__g3 muro__g3
           muro__g2 = Muro__Stream muro__g1 muro__g2
       """},
      {:muro__streamEL,
       """
       muro__streamEL :: Muro__Pair a s -> Muro__Stream a
       muro__streamEL muro__g0 = Muro__Stream muro__g1 muro__g2
         where
           Muro__Pair muro__g1 _ = muro__g0
           muro__g2 = Muro__Stream muro__g1 muro__g2
       """},
      {:muro__pack,
       """
       muro__pack :: [MuroWord.Word8] -> Muro__Bytes
       muro__pack [] = Muro__BytesNil
       muro__pack (muro__g0 : muro__g1) = Muro__BytesCons muro__g0 (muro__pack muro__g1)
       """},
      {:muro__bcat,
       """
       muro__bcat :: Muro__Bytes -> Muro__Bytes -> Muro__Bytes
       muro__bcat Muro__BytesNil !muro__g0 = muro__g0
       muro__bcat (Muro__BytesCons muro__g0 muro__g1) !muro__g2 =
         Muro__BytesCons muro__g0 (muro__bcat muro__g1 muro__g2)
       """},
      {:muro__blen,
       """
       muro__blen :: Muro__Bytes -> MuroWord.Word64
       muro__blen muro__g0 = muro__blengo muro__g0 0

       muro__blengo :: Muro__Bytes -> MuroWord.Word64 -> MuroWord.Word64
       muro__blengo Muro__BytesNil !muro__g0 = muro__g0
       muro__blengo (Muro__BytesCons _ muro__g0) !muro__g1 =
         muro__blengo muro__g0 (muro__g1 MuroP.+ 1)
       """},
      {:muro__bsub,
       """
       muro__bsub :: Muro__Bytes -> MuroWord.Word64 -> MuroWord.Word64 -> Muro__Bytes
       muro__bsub muro__g0 muro__g1 muro__g2 =
         case muro__bdrop muro__g0 muro__g1 of
           Muro__None -> Muro__BytesNil
           Muro__Some muro__g3 ->
             case muro__btake muro__g3 muro__g2 of
               Muro__None -> Muro__BytesNil
               Muro__Some muro__g4 -> muro__g4

       muro__bdrop :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt Muro__Bytes
       muro__bdrop muro__g0 0 = Muro__Some muro__g0
       muro__bdrop Muro__BytesNil _ = Muro__None
       muro__bdrop (Muro__BytesCons _ muro__g0) muro__g1 = muro__bdrop muro__g0 (muro__g1 MuroP.- 1)

       muro__btake :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt Muro__Bytes
       muro__btake _ 0 = Muro__Some Muro__BytesNil
       muro__btake Muro__BytesNil _ = Muro__None
       muro__btake (Muro__BytesCons muro__g0 muro__g1) muro__g2 =
         case muro__btake muro__g1 (muro__g2 MuroP.- 1) of
           Muro__None -> Muro__None
           Muro__Some muro__g3 -> Muro__Some (Muro__BytesCons muro__g0 muro__g3)
       """},
      {:muro__bget,
       """
       muro__bget :: Muro__Bytes -> MuroWord.Word64 -> Muro__Opt MuroWord.Word8
       muro__bget (Muro__BytesCons muro__g0 _) 0 = Muro__Some muro__g0
       muro__bget (Muro__BytesCons _ muro__g0) muro__g1 = muro__bget muro__g0 (muro__g1 MuroP.- 1)
       muro__bget Muro__BytesNil _ = Muro__None
       """},
      {:muro__btil,
       """
       muro__btil :: Muro__Bytes -> MuroWord.Word8 -> Muro__Bytes
       muro__btil Muro__BytesNil _ = Muro__BytesNil
       muro__btil (Muro__BytesCons muro__g0 muro__g1) muro__g2
         | muro__g0 MuroP.== muro__g2 = Muro__BytesNil
         | MuroP.otherwise = Muro__BytesCons muro__g0 (muro__btil muro__g1 muro__g2)
       """},
      {:muro__baft,
       """
       muro__baft :: Muro__Bytes -> MuroWord.Word8 -> Muro__Bytes
       muro__baft Muro__BytesNil _ = Muro__BytesNil
       muro__baft (Muro__BytesCons muro__g0 muro__g1) muro__g2
         | muro__g0 MuroP.== muro__g2 = muro__g1
         | MuroP.otherwise = muro__baft muro__g1 muro__g2
       """},
      {:muro__bfold,
       """
       muro__bfold :: (MuroWord.Word8 -> Muro__Bytes -> a -> a) -> a -> Muro__Bytes -> a
       muro__bfold _ !muro__g0 Muro__BytesNil = muro__g0
       muro__bfold muro__g0 !muro__g1 (Muro__BytesCons muro__g2 muro__g3) =
         muro__bfold muro__g0 (muro__g0 muro__g2 muro__g3 muro__g1) muro__g3
       """},
      {:muro__utf8,
       """
       muro__utf8 :: MuroP.String -> Muro__Bytes
       muro__utf8 muro__g0 = muro__utf8go (muro__deep muro__g0)

       muro__utf8go :: MuroP.String -> Muro__Bytes
       muro__utf8go [] = Muro__BytesNil
       muro__utf8go (muro__g0 : muro__g1) =
         let !muro__g2 = MuroP.fromEnum muro__g0
             !muro__g3 = muro__utf8go muro__g1
         in muro__utf8cp muro__g2 muro__g3

       muro__utf8cp :: MuroP.Int -> Muro__Bytes -> Muro__Bytes
       muro__utf8cp muro__g0 muro__g1
         | muro__g0 MuroP.< 128 = Muro__BytesCons (MuroP.fromIntegral muro__g0) muro__g1
         | muro__g0 MuroP.< 2048 =
             Muro__BytesCons (MuroP.fromIntegral (192 MuroP.+ MuroP.quot muro__g0 64))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem muro__g0 64)) muro__g1)
         | muro__g0 MuroP.< 65536 =
             Muro__BytesCons (MuroP.fromIntegral (224 MuroP.+ MuroP.quot muro__g0 4096))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot muro__g0 64) 64))
                 (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem muro__g0 64)) muro__g1))
         | MuroP.otherwise =
             Muro__BytesCons (MuroP.fromIntegral (240 MuroP.+ MuroP.quot muro__g0 262144))
               (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot muro__g0 4096) 64))
                 (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem (MuroP.quot muro__g0 64) 64))
                   (Muro__BytesCons (MuroP.fromIntegral (128 MuroP.+ MuroP.rem muro__g0 64)) muro__g1)))
       """}
    ]
  end

  @widths [
    {:u8, "U8", "MuroWord.Word8", 256, 8, false},
    {:u32, "U32", "MuroWord.Word32", 4_294_967_296, 32, false},
    {:u64, "U64", "MuroWord.Word64", @u64, 64, false},
    {:i64, "I64", "MuroInt.Int64", @u64, 64, true}
  ]

  defp word_chunks do
    Enum.flat_map(@widths, fn {_k, tag, ty, mod, bits, signed?} ->
      [
        {:"muro__of#{tag}", of_src(tag, ty, mod, signed?)},
        {:"muro__ton#{tag}", ton_src(tag, ty, signed?)},
        {:"muro__shl#{tag}", shl_src(tag, ty, bits)},
        {:"muro__shr#{tag}", shr_src(tag, ty, bits, signed?)},
        {:"muro__cadd#{tag}", checked_src("cadd", tag, ty, mod, signed?, "+")},
        {:"muro__csub#{tag}", checked_src("csub", tag, ty, mod, signed?, "-")},
        {:"muro__cmul#{tag}", checked_src("cmul", tag, ty, mod, signed?, "*")},
        {:"muro__div#{tag}", div_src(tag, ty, signed?)},
        {:"muro__rem#{tag}", rem_src(tag, ty, signed?)}
      ]
    end)
  end

  defp of_src(tag, ty, _mod, true) do
    """
    muro__of#{tag} :: MuroNat.Natural -> #{ty}
    muro__of#{tag} !muro__g0 = MuroP.fromInteger (MuroP.toInteger (muro__g0 `MuroP.rem` #{@u64}))
    """
  end

  defp of_src(tag, ty, mod, false) do
    """
    muro__of#{tag} :: MuroNat.Natural -> #{ty}
    muro__of#{tag} !muro__g0 = MuroP.fromIntegral (muro__g0 `MuroP.rem` #{mod})
    """
  end

  defp ton_src(tag, ty, true) do
    """
    muro__ton#{tag} :: #{ty} -> MuroNat.Natural
    muro__ton#{tag} !muro__g0 =
      if muro__g0 MuroP.< 0
        then MuroP.fromInteger ((MuroP.toInteger muro__g0) MuroP.+ #{@u64})
        else MuroP.fromIntegral muro__g0
    """
  end

  defp ton_src(tag, ty, false) do
    """
    muro__ton#{tag} :: #{ty} -> MuroNat.Natural
    muro__ton#{tag} !muro__g0 = MuroP.fromIntegral muro__g0
    """
  end

  defp shl_src(tag, ty, bits) do
    """
    muro__shl#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shl#{tag} !muro__g0 !muro__g1 =
      if muro__g1 MuroP.>= #{bits} then 0 else MuroBits.shiftL muro__g0 (MuroP.fromIntegral muro__g1)
    """
  end

  defp shr_src(tag, ty, bits, true) do
    """
    muro__shr#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shr#{tag} !muro__g0 !muro__g1 =
      if muro__g1 MuroP.>= #{bits}
        then (if muro__g0 MuroP.< 0 then -1 else 0)
        else MuroBits.shiftR muro__g0 (MuroP.fromIntegral muro__g1)
    """
  end

  defp shr_src(tag, ty, bits, false) do
    """
    muro__shr#{tag} :: #{ty} -> MuroNat.Natural -> #{ty}
    muro__shr#{tag} !muro__g0 !muro__g1 =
      if muro__g1 MuroP.>= #{bits} then 0 else MuroBits.shiftR muro__g0 (MuroP.fromIntegral muro__g1)
    """
  end

  defp checked_src(op, tag, ty, mod, false, sym) do
    body =
      if sym == "-" do
        "if muro__g1 MuroP.<= muro__g0 then Muro__Some (muro__g0 MuroP.- muro__g1) else Muro__None"
      else
        """
        let !muro__g2 = ((MuroP.fromIntegral muro__g0) MuroP.#{sym} (MuroP.fromIntegral muro__g1)) :: MuroNat.Natural
          in if muro__g2 MuroP.< #{mod} then Muro__Some (MuroP.fromIntegral muro__g2) else Muro__None
        """
      end

    """
    muro__#{op}#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__#{op}#{tag} !muro__g0 !muro__g1 =
      #{body}
    """
  end

  defp checked_src(op, tag, ty, _mod, true, sym) do
    """
    muro__#{op}#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__#{op}#{tag} !muro__g0 !muro__g1 =
      let !muro__g2 = ((MuroP.toInteger muro__g0) MuroP.#{sym} (MuroP.toInteger muro__g1)) :: MuroP.Integer
      in if (muro__g2 MuroP.>= #{@i64_min}) MuroP.&& (muro__g2 MuroP.<= #{@i64_max})
           then Muro__Some (MuroP.fromInteger muro__g2)
           else Muro__None
    """
  end

  defp div_src(tag, ty, false) do
    """
    muro__div#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__div#{tag} !muro__g0 !muro__g1 =
      if muro__g1 MuroP.== 0 then Muro__None else Muro__Some (MuroP.quot muro__g0 muro__g1)
    """
  end

  defp div_src(tag, ty, true) do
    """
    muro__div#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__div#{tag} !muro__g0 !muro__g1
      | muro__g1 MuroP.== 0 = Muro__None
      | (muro__g0 MuroP.== (MuroP.fromInteger (#{@i64_min}) :: #{ty})) MuroP.&& (muro__g1 MuroP.== (-1)) = Muro__None
      | MuroP.otherwise = Muro__Some (MuroP.quot muro__g0 muro__g1)
    """
  end

  defp rem_src(tag, ty, false) do
    """
    muro__rem#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__rem#{tag} !muro__g0 !muro__g1 =
      if muro__g1 MuroP.== 0 then Muro__None else Muro__Some (MuroP.rem muro__g0 muro__g1)
    """
  end

  defp rem_src(tag, ty, true) do
    """
    muro__rem#{tag} :: #{ty} -> #{ty} -> Muro__Opt #{ty}
    muro__rem#{tag} !muro__g0 !muro__g1
      | muro__g1 MuroP.== 0 = Muro__None
      | (muro__g0 MuroP.== (MuroP.fromInteger (#{@i64_min}) :: #{ty})) MuroP.&& (muro__g1 MuroP.== (-1)) = Muro__None
      | MuroP.otherwise = Muro__Some (MuroP.rem muro__g0 muro__g1)
    """
  end
end
