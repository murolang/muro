defmodule Muro.Emit.NatPrim do
  @moduledoc """
  Library `Nat` runs whose Elixir body is the host integer operation.

  A `Nat` is a non-negative integer in emitted Elixir, so the checked
  recursion of `plus` would still take one call per unit. A run is
  emitted as the integer operation that definition computes only when
  its erased type and body match the pinned library definition and every
  global that type and body reach resolves, in the book being checked
  or emitted, to a definition that is itself pinned. A helper such as
  `quotGo` is pinned the same way and is not itself a host operation.
  A data type or constructor is pinned when it matches the library
  declaration, and the names in that declaration must resolve the same
  way. A missing name, a shadowed name, or a mutant of the body is not
  pinned and keeps the emitted recursion. The name in the term is the
  name after imports are joined. It is looked up as written.

  The replacement is trusted: the emitted body is not the checked term.
  `agda/Muro/NatPrim.agda` proves, under `--safe --without-K`, that each operation
  below, read over ℤ, equals a clause-for-clause transcription of its
  library definition at every natural number. `times` is the product.
  `quot` and `rem` are quotient and remainder, and both are `0` when the
  divisor is `0`. Each bundled definition's de Bruijn type and body is
  pinned here, and so are the helper runs `quotGo` and `remGo` that
  `quot` and `rem` call. Those helpers, and every other global a pinned
  body reaches, have to be pinned in the book or the run keeps its
  clauses. An edit of the prelude or standard library fails loudly and
  points at that transcription. Elixir integer arithmetic being ℤ
  arithmetic, and the guard that admits only non-negative integers,
  remain the trust. The checker uses the same pins for a closed
  application. The pinned definition is a `run`. An evidence or spec
  copy with the same type and body is not pinned, so it stays stuck.
  `test/muro_emit_nat_test.exs` compares each operation with the emitted
  recursion as a regression test, and checks the pins.
  """

  alias Muro.{Ast, Grade, Hash, Parser, Prelude, Std}

  @key {__MODULE__, :library}

  # {source book, name, Elixir body over x0, x1}
  @prims [
    {:prelude, "pred", "Kernel.max(x0 - 1, 0)"},
    {:prelude, "plus", "x0 + x1"},
    {"le.muro", "max", "Kernel.max(x0, x1)"},
    {"le.muro", "min", "Kernel.min(x0, x1)"},
    {"le.muro", "minus", "Kernel.max(x0 - x1, 0)"},
    {"ord.muro", "compare", "cond do\n  x0 < x1 -> :lt\n  x0 == x1 -> :eq\n  true -> :gt\nend"},
    {"word.muro", "times", "x0 * x1"},
    {"word.muro", "quot", "if x1 == 0, do: 0, else: div(x0, x1)"},
    {"word.muro", "rem", "if x1 == 0, do: 0, else: Kernel.rem(x0, x1)"}
  ]

  # Helpers of `quot` and `rem`. They stay the structural recursion.
  # A silent edit of either body fails the pin below.
  @helpers ["quotGo", "remGo"]

  # SHA-256 of a canonical encoding of `{type, body}` for each library
  # definition, as `Ast.to_db/1` produces it. The encoding is a tagged
  # iodata walk, not `:erlang.term_to_binary`, so the digest is stable
  # across Elixir and OTP releases and changes when the type or body
  # does. A mismatch means the bundled definition drifted from the
  # transcription in `agda/Muro/NatPrim.agda`.
  @pins %{
    "pred" => "02aee20788b297e42c824e19a7e7dcd29dee8911cafb408fd1611e92e8b0be39",
    "plus" => "ded3c010a3818d6da10d8bd182e1d6e574c68b397415849c5c7aa75c89693d6a",
    "max" => "8a84eba23fbb0c7144a0fd47320efe244795d70cb1df7b969ad9e1c059ca7ec3",
    "min" => "3e82ac2fb4c859ac4af5ccd6d79d493ac508c1d0efade3d24a09a9cedeedd4f3",
    "minus" => "b492fe129ca23272622f5e1fd1b0a3c1ff1887994bf49ea388b355eb050f3352",
    "compare" => "a5106a8860bffb32667b1d7cc278a2289fe095cc4b072b174afb7d7c1e08871e",
    "times" => "2a2ff5db141ac946903facbfb38026fb880fc2617c370695af3c863bd67db43e",
    "quot" => "93abdc1c02d459bf3c0ad06b5254005a53e896449600e6267aba472798b5835e",
    "rem" => "aec7a8a84a1219d5153a23afa099f138be64e9d123224f3caf7040b7e55d8294"
  }

  @helper_pins %{
    "quotGo" => "b6dd8a5cd3f12b4b98b50970e68e98865c11395d368af5de59d30256cad7011a",
    "remGo" => "af2bfa5d31a3cac196ba06e31f0ee2145676b53b7b54526f0e21dd74d10bfbe8"
  }

  @pin_names @pins |> Map.keys() |> Enum.sort()
  @prim_names @prims |> Enum.map(&elem(&1, 1)) |> Enum.sort()

  if @pin_names != @prim_names do
    raise "Muro.Emit.NatPrim pins and prims disagree: #{inspect(@pin_names)} vs #{inspect(@prim_names)}"
  end

  @doc """
  `{:ok, params, body}` when `decl` is a library definition with a host
  body in `book`, otherwise `:error`. `params` are the Elixir parameter
  names.

  The erased type and body must match the pin, and every global they
  reach must resolve in `book` to a definition that is itself pinned.
  `book` is the named book emit walks. The checker uses `op_db/2`.
  """
  def body(decl, book) when is_map(decl) and is_list(book) do
    case classify(decl, book, :named, library()) do
      {:ok, _op, src, ty} -> {:ok, params(ty), src}
      :error -> :error
    end
  end

  def body(_decl, _book), do: :error

  # The largest `Nat` a checked `u64` host can hold. A Peano node per
  # unit cannot reach this on a machine whose addresses are 64 bits, so
  # the C, Rust, and Zig backends trap at the next `suc` instead of
  # allocating until they run out of memory.
  @u64_max 18_446_744_073_709_551_615

  @doc """
  The largest natural that fits in an unsigned 64-bit host integer.
  """
  def u64_max, do: @u64_max

  @doc """
  The emit-time refusal for a numeral above `u64_max/0`. C, Rust, and
  Zig share this text, so it names no backend.
  """
  def numeral_error, do: "nat: numeral does not fit in u64"

  @doc """
  `{:ok, op}` when `decl` is a library `Nat` run a backend may lower to
  a host integer operation. `op` is `:pred`, `:plus`, `:max`, `:min`,
  `:minus`, `:compare`, `:times`, `:quot`, or `:rem`. Any other decl,
  including a mutant of a library body, is `:error` and keeps the
  emitted recursion.

  The pin is the same one `body/2` uses.
  """
  def op(decl, book) when is_map(decl) and is_list(book) do
    case classify(decl, book, :named, library()) do
      {:ok, op, _src, _ty} -> {:ok, op}
      :error -> :error
    end
  end

  def op(_decl, _book), do: :error

  @doc """
  `op/2` for a declaration whose type and body are already de Bruijn,
  which is how the checker stores a book. A named declaration uses
  `op/2`. `to_db` on a de Bruijn term is not that conversion.
  """
  def op_db(decl, book) when is_map(decl) and is_list(book) do
    op_db(decl, book, library())
  end

  def op_db(_decl, _book), do: :error

  # `pins` is the table `classify/4` reads: `prims`, `helpers`, `data`,
  # and `ctors`. The checker calls `op_table/1`, which uses the bundled
  # library. A test of a chain the library does not contain passes its
  # own table here. Nothing in the checker reads that table.
  @doc false
  def op_db(decl, book, pins) when is_map(decl) and is_list(book) and is_map(pins) do
    case classify(decl, book, :db, pins) do
      {:ok, op, _src, _ty} -> {:ok, op}
      :error -> :error
    end
  end

  def op_db(_decl, _book, _pins), do: :error

  # One index for the whole book. `build_index` asks this once. The
  # index is built when the book names a pinned run. A book that names
  # none returns an empty table.
  @doc false
  def op_table(book) when is_list(book) do
    pins = library()
    prims = Map.get(pins, :prims, %{})

    candidates =
      Enum.filter(book, fn d ->
        name = Map.get(d, :name)
        is_binary(name) and is_map_key(prims, name) and Map.get(d, :kind) != :data
      end)

    case candidates do
      [] ->
        %{}

      _ ->
        index = index_book(book)

        Enum.reduce(candidates, %{}, fn d, acc ->
          case classify_at(d, index, :db, pins) do
            {:ok, op, _src, _ty} -> Map.put_new(acc, Map.get(d, :name), op)
            :error -> acc
          end
        end)
    end
  end

  def op_table(_book), do: %{}

  @doc """
  `op/2` for the declaration in `book` named `name`, or `:error`.

  The declaration is the first one of that name in book order. A later
  copy is not the one the checker would unfold.
  """
  def op_of(name, book) when is_binary(name) and is_list(book) do
    case resolve(index_book(book), name) do
      {:def, decl} -> op(decl, book)
      _ -> :error
    end
  end

  @doc """
  `{:ok, op}` when `decl` is the library run `lib_name` under another
  name. The erased type and body match once `decl.name` is read as
  `lib_name`, and every other global resolves in `book` to a pinned
  definition. A recursive call of `decl` is that run, not a lookup of
  `lib_name`. The assembly image uses this for a copy of `times`.
  """
  def pinned_as(decl, book, lib_name)
      when is_map(decl) and is_list(book) and is_binary(lib_name) do
    pinned_as(decl, book, lib_name, library())
  end

  def pinned_as(_decl, _book, _lib_name), do: :error

  @doc false
  def pinned_as(%{name: self} = decl, book, lib_name, pins)
      when is_binary(self) and is_list(book) and is_binary(lib_name) and is_map(pins) do
    index = index_book(book)

    with {:def, first} <- resolve(index, self),
         true <- Map.get(first, :mode) == :run,
         true <- same_decl?(first, decl),
         {:ok, ty, body} <- db_pair(decl, :named),
         {:ok, {lib_ty, lib_body, src}} <- Map.fetch(Map.get(pins, :prims, %{}), lib_name),
         true <- rename_self(ty, self, lib_name) == lib_ty,
         true <- rename_self(body, self, lib_name) == lib_body,
         op when is_atom(op) <- prim_op(src),
         true <-
           Enum.all?(globals(ty) ++ globals(body), fn name ->
             hold?(name, index, :named, pins, MapSet.new([self]))
           end) do
      {:ok, op}
    else
      _ -> :error
    end
  end

  def pinned_as(_decl, _book, _lib_name, _pins), do: :error

  @doc """
  True when `name` is a `spec Type` alias whose body is `Nat`, followed
  through further aliases. The elaborator leaves that alias `:opaque`.
  C, Rust, and Zig lower it to the host integer.
  """
  def nat_alias?(book, name) when is_list(book) and is_binary(name) do
    nat_type?(book, {:var, name}, MapSet.new())
  end

  @doc """
  Replace an opaque parameter or result with `:nat` when the run's
  written type is a `Nat` alias. Other layouts stay as the elaborator
  recorded them. A generated step has no declaration and is unchanged.
  """
  def refine_funs(funs, book, opts \\ [])
      when is_list(funs) and is_list(book) and is_list(opts) do
    Enum.map(funs, &refine_fun(&1, book, Keyword.get(opts, :type_param, false)))
  end

  defp refine_fun(%{generated: true} = fun, _book, _slot?), do: fun

  defp refine_fun(%{name: name, params: params, ret: ret} = fun, book, slot?)
       when is_list(params) do
    case decl_type(book, name) do
      nil ->
        fun

      ty ->
        if slot? do
          all_specs = Muro.IR.spec_defs(book)
          {alays, aret} = sig_lays_norm(book, ty, [], %{}, all_specs, MapSet.new(), 4096)
          apply_sig_marks(fun, params, ret, alays, aret)
        else
          {alays, aret} = sig_lays_plain(book, ty, [], MapSet.new())
          apply_sig_marks(fun, params, ret, alays, aret)
        end
    end
  end

  defp refine_fun(fun, _book, _slot?), do: fun

  defp apply_sig_marks(fun, params, ret, alays, aret) do
    if length(alays) == length(params) do
      params =
        params
        |> Enum.zip(alays)
        |> Enum.map(fn {{n, lay, g}, mark} -> {n, host_lay(lay, mark), g} end)

      %{fun | params: params, ret: host_lay(ret, aret)}
    else
      fun
    end
  end

  defp host_lay(_lay, :nat), do: :nat
  defp host_lay(:opaque, :slot), do: :slot
  defp host_lay(lay, _mark), do: lay

  defp sig_lays_plain(book, {:pi, q, a, x, b}, acc, bound) do
    next_bound = if is_binary(x) and x != "_", do: MapSet.put(bound, x), else: bound

    if Grade.kernel_qty(q) == :erased do
      sig_lays_plain(book, b, acc, next_bound)
    else
      mark = if nat_type?(book, a, MapSet.new(), bound), do: :nat, else: :keep
      sig_lays_plain(book, b, acc ++ [mark], next_bound)
    end
  end

  defp sig_lays_plain(book, ret, acc, bound) do
    mark = if nat_type?(book, ret, MapSet.new(), bound), do: :nat, else: :keep
    {acc, mark}
  end

  defp sig_lays_norm(_book, _ty, acc, _env, _all_specs, _seen, fuel) when fuel <= 0,
    do: {acc, :keep}

  defp sig_lays_norm(book, ty, acc, env, all_specs, seen, fuel) do
    case Muro.IR.whnf_spec(ty, env, all_specs, seen, fuel, book) do
      {:head, {:pi, q, a, x, b}, head_env, [], head_seen, rem_fuel} ->
        next_env = if is_binary(x) and x != "_", do: Map.put(head_env, x, :opaque), else: head_env

        if Grade.kernel_qty(q) == :erased do
          sig_lays_norm(book, b, acc, next_env, all_specs, head_seen, rem_fuel)
        else
          mark = boundary_mark_norm(book, a, head_env, all_specs, head_seen, rem_fuel)
          sig_lays_norm(book, b, acc ++ [mark], next_env, all_specs, head_seen, rem_fuel)
        end

      _ ->
        {acc, boundary_mark_norm(book, ty, env, all_specs, seen, fuel)}
    end
  end

  defp boundary_mark_norm(_book, _ty, _env, _all_specs, _seen, fuel) when fuel <= 0, do: :keep

  defp boundary_mark_norm(book, ty, env, all_specs, seen, fuel) do
    case Muro.IR.whnf_spec(ty, env, all_specs, seen, fuel, book) do
      {:head, :nat, _env, [], _seen, _fuel} ->
        :nat

      {:free, "Nat", [], _seen, _fuel} ->
        :nat

      {:head, {:pi, q, _a, x, b}, head_env, [], head_seen, rem_fuel} ->
        if Grade.kernel_qty(q) == :erased do
          next_env =
            if is_binary(x) and x != "_", do: Map.put(head_env, x, :opaque), else: head_env

          boundary_mark_norm(book, b, next_env, all_specs, head_seen, rem_fuel)
        else
          :keep
        end

      {:bound_opaque, _name, [], _seen, _fuel} ->
        :slot

      {:free, name, [], res_seen, _fuel} ->
        if not MapSet.member?(res_seen, name) and type_param_name?(book, name),
          do: :slot,
          else: :keep

      _ ->
        :keep
    end
  end

  defp type_param_name?(book, name) do
    not Enum.any?(book, fn d ->
      Map.get(d, :name) == name and
        (Map.get(d, :kind) == :data or
           (Map.get(d, :mode) == :spec and Map.get(d, :type) == :typ))
    end)
  end

  defp decl_type(book, name) do
    Enum.find_value(book, fn
      %{name: ^name, type: ty} = d ->
        if Map.get(d, :kind) in [:data, :repr, :prefix, :place, :scheme], do: nil, else: ty

      _ ->
        nil
    end)
  end

  defp nat_type?(book, ty, seen), do: nat_type?(book, ty, seen, MapSet.new())

  defp nat_type?(_book, :nat, _seen, _bound), do: true
  defp nat_type?(_book, {:var, "Nat"}, _seen, _bound), do: true
  defp nat_type?(_book, {:def, "Nat"}, _seen, _bound), do: true
  defp nat_type?(book, {:ann, e, _}, seen, bound), do: nat_type?(book, e, seen, bound)

  defp nat_type?(book, {:var, name}, seen, bound) do
    if MapSet.member?(bound, name), do: false, else: nat_alias_body?(book, name, seen)
  end

  defp nat_type?(book, {:def, name}, seen, bound) do
    if MapSet.member?(bound, name), do: false, else: nat_alias_body?(book, name, seen)
  end

  defp nat_type?(_book, _ty, _seen, _bound), do: false

  defp nat_alias_body?(book, name, seen) do
    if MapSet.member?(seen, name) do
      false
    else
      case Enum.find(book, fn d ->
             Map.get(d, :name) == name and Map.get(d, :mode) == :spec and
               Map.get(d, :type) == :typ and Map.get(d, :kind) != :data
           end) do
        %{body: body} -> nat_type?(book, body, MapSet.put(seen, name))
        _ -> false
      end
    end
  end

  # `form` is `:named` for an emit book and `:db` for a checker book.
  # A de Bruijn variable is `{:var, index}`. `to_db` on that term is not
  # the named conversion, so the two forms stay apart.
  defp classify(decl, book, form, pins) do
    classify_at(decl, index_book(book), form, pins)
  end

  defp classify_at(decl, index, form, pins) do
    name = Map.get(decl, :name)

    # `first` is the definition the checker unfolds. An evidence or spec
    # copy with the library type and body is not a run, so it is not this
    # operation and stays stuck under `Check.normalize/3`.
    with true <- is_binary(name),
         {:def, first} <- resolve(index, name),
         true <- Map.get(first, :mode) == :run,
         true <- same_decl?(first, decl),
         {:ok, :host} <- own_match(decl, form, pins),
         true <- deps_hold?(decl, index, form, pins, MapSet.new([name])),
         {:ok, {ty, _body, src}} <- Map.fetch(Map.get(pins, :prims, %{}), name),
         op when is_atom(op) <- prim_op(src) do
      {:ok, op, src, ty}
    else
      _ -> :error
    end
  end

  defp own_match(d, form, pins) do
    name = Map.get(d, :name)

    with true <- is_binary(name),
         {:ok, ty, body} <- db_pair(d, form) do
      cond do
        pin_eq?(Map.get(pins, :prims, %{}), name, ty, body) -> {:ok, :host}
        pin_eq?(Map.get(pins, :helpers, %{}), name, ty, body) -> {:ok, :helper}
        true -> :error
      end
    else
      _ -> :error
    end
  end

  # A caller may copy a declaration to change a flag such as `:export`.
  # The pin cares about the type and the body. A later declaration of
  # the same name with a different body is not the one that is unfolded.
  defp same_decl?(a, b) do
    Map.get(a, :name) == Map.get(b, :name) and Map.get(a, :type) == Map.get(b, :type) and
      Map.get(a, :body) == Map.get(b, :body) and Map.get(a, :kind) == Map.get(b, :kind)
  end

  defp pin_eq?(map, name, ty, body) do
    case Map.fetch(map, name) do
      {:ok, {^ty, ^body, _src}} -> true
      {:ok, {^ty, ^body}} -> true
      _ -> false
    end
  end

  defp deps_hold?(d, index, form, pins, seen) do
    case db_pair(d, form) do
      {:ok, ty, body} ->
        Enum.all?(globals(ty) ++ globals(body), &hold?(&1, index, form, pins, seen))

      :error ->
        false
    end
  end

  # Seen names are already pinned on this path. A recursive call, and a
  # cycle through two pinned definitions, stops there. The frame that
  # added the name has already matched that definition's own pin.
  defp hold?(:unresolved, _index, _form, _pins, _seen), do: false

  defp hold?(name, index, form, pins, seen) do
    cond do
      MapSet.member?(seen, name) ->
        true

      true ->
        case resolve(index, name) do
          {:def, d} ->
            case own_match(d, form, pins) do
              {:ok, _} -> deps_hold?(d, index, form, pins, MapSet.put(seen, name))
              :error -> false
            end

          {:data, d} ->
            data_hold?(d, index, form, pins, seen)

          {:ctor, owner} ->
            Map.get(Map.get(pins, :ctors, %{}), name) == Map.get(owner, :name) and
              data_hold?(owner, index, form, pins, seen)

          :missing ->
            false
        end
    end
  end

  defp data_hold?(d, index, form, pins, seen) do
    name = Map.get(d, :name)

    cond do
      not is_binary(name) ->
        false

      MapSet.member?(seen, name) ->
        true

      true ->
        case data_db(d, form) do
          {:ok, db} ->
            fp = data_fp_db(db)

            case Map.fetch(Map.get(pins, :data, %{}), name) do
              {:ok, ^fp} ->
                seen = MapSet.put(seen, name)
                Enum.all?(data_globals_db(db), &hold?(&1, index, form, pins, seen))

              _ ->
                false
            end

          :error ->
            false
        end
    end
  end

  defp db_pair(%{type: ty, body: body}, :db) do
    {:ok, Grade.erase(ty), Grade.erase(body)}
  end

  defp db_pair(%{type: ty, body: body}, :named) do
    with {:ok, ty} <- Ast.to_db(Grade.erase(ty)),
         {:ok, body} <- Ast.to_db(Grade.erase(body)) do
      {:ok, ty, body}
    else
      _ -> :error
    end
  end

  defp db_pair(_, _), do: :error

  defp data_db(d, :named) do
    case Ast.data_to_db(Grade.erase(d)) do
      {:ok, db} -> {:ok, db}
      _ -> :error
    end
  end

  defp data_db(d, :db), do: {:ok, Grade.erase(d)}

  defp data_fp_db(%{name: name, params: params, ctors: ctors} = d) when is_list(ctors) do
    ctors =
      Enum.map(ctors, fn c ->
        %{name: c.name, type: c.type, bounds: Map.get(c, :bounds, %{})}
      end)

    %{
      name: name,
      params: params,
      indices: Map.get(d, :indices, []),
      ctors: ctors,
      unboxed: Map.get(d, :unboxed) == true
    }
  end

  defp data_globals_db(%{params: params, ctors: ctors} = d) do
    [params, Map.get(d, :indices, []) | Enum.map(ctors, & &1.type)]
    |> Enum.flat_map(&globals/1)
  end

  # The first declaration of a name wins, and a definition wins over a
  # data type and a constructor of the same name. That is the order
  # `Muro.Check` unfolds. A name the book does not declare is missing,
  # which is not pinned. The stored name is used as written, so a dotted
  # name is not a suffix of another definition.
  defp index_book(book) do
    Enum.reduce(book, %{defs: %{}, datas: %{}, ctors: %{}}, fn d, acc ->
      name = Map.get(d, :name)

      cond do
        not is_binary(name) ->
          acc

        Map.get(d, :kind) == :data ->
          ctors =
            Enum.reduce(Map.get(d, :ctors, []), acc.ctors, fn c, cs ->
              cname = Map.get(c, :name)
              if is_binary(cname), do: Map.put_new(cs, cname, d), else: cs
            end)

          %{acc | datas: Map.put_new(acc.datas, name, d), ctors: ctors}

        true ->
          %{acc | defs: Map.put_new(acc.defs, name, d)}
      end
    end)
  end

  defp resolve(index, name) when is_binary(name) do
    cond do
      d = index.defs[name] -> {:def, d}
      d = index.datas[name] -> {:data, d}
      owner = index.ctors[name] -> {:ctor, owner}
      true -> :missing
    end
  end

  defp resolve(_index, _name), do: :missing

  defp globals(term), do: globals(term, [])

  defp globals({:def, name}, acc) when is_binary(name), do: [name | acc]
  defp globals({:def, _}, acc), do: [:unresolved | acc]

  defp globals(t, acc) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.reduce(acc, &globals/2)
  end

  defp globals(t, acc) when is_list(t), do: Enum.reduce(t, acc, &globals/2)
  defp globals(_t, acc), do: acc

  defp rename_self({:def, name}, name, to), do: {:def, to}

  defp rename_self(t, name, to) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&rename_self(&1, name, to)) |> List.to_tuple()
  end

  defp rename_self(t, name, to) when is_list(t), do: Enum.map(t, &rename_self(&1, name, to))
  defp rename_self(t, _name, _to), do: t

  defp prim_op("Kernel.max(x0 - 1, 0)"), do: :pred
  defp prim_op("x0 + x1"), do: :plus
  defp prim_op("Kernel.max(x0, x1)"), do: :max
  defp prim_op("Kernel.min(x0, x1)"), do: :min
  defp prim_op("Kernel.max(x0 - x1, 0)"), do: :minus
  defp prim_op("x0 * x1"), do: :times
  defp prim_op("if x1 == 0, do: 0, else: div(x0, x1)"), do: :quot
  defp prim_op("if x1 == 0, do: 0, else: Kernel.rem(x0, x1)"), do: :rem

  defp prim_op("cond do\n  x0 < x1 -> :lt\n  x0 == x1 -> :eq\n  true -> :gt\nend"), do: :compare

  defp prim_op(_), do: nil

  @doc """
  Lowercase hex SHA-256 of a canonical encoding of the de Bruijn
  `{type, body}`.
  """
  def digest({type, body}), do: Hash.sha256(encode({type, body}))

  @doc """
  `:ok` when every pinned library definition in `lib` matches its pin,
  otherwise `{:error, message}`. The message names the drifted
  definition and points at `agda/Muro/NatPrim.agda`.

  `lib` is a map of `name => {type, body}` or
  `name => {type, body, elixir}`. `verify_pins/0` checks the bundled
  library.
  """
  def verify_pins(), do: verify_pins(library_defs())

  def verify_pins(lib) when is_map(lib) do
    Enum.reduce_while(expected_names(), :ok, fn name, :ok ->
      case entry(lib, name) do
        {:ok, {ty, body}} ->
          if digest({ty, body}) == Map.fetch!(@pins, name) do
            {:cont, :ok}
          else
            {:halt, {:error, drift_message(name)}}
          end

        :error ->
          {:halt, {:error, drift_message(name)}}
      end
    end)
  end

  @doc """
  Raises if a bundled or supplied library definition does not match its
  pin. See `verify_pins/1`.
  """
  def verify_pins!(), do: verify_pins!(library_defs())

  def verify_pins!(lib) when is_map(lib) do
    case verify_pins(lib) do
      :ok -> :ok
      {:error, message} -> raise ArgumentError, message
    end
  end

  @doc false
  def library_defs, do: library().prims

  defp entry(lib, name) do
    case Map.fetch(lib, name) do
      {:ok, {ty, body, _elixir}} -> {:ok, {ty, body}}
      {:ok, {ty, body}} -> {:ok, {ty, body}}
      :error -> :error
    end
  end

  defp expected_names, do: Enum.map(@prims, &elem(&1, 1))

  defp drift_message(name) do
    "library definition #{name} no longer matches its pin; " <>
      "update the transcription and proof in agda/Muro/NatPrim.agda together with this pin"
  end

  defp encode(atom) when is_atom(atom), do: ["A", Atom.to_string(atom), 0]
  defp encode(n) when is_integer(n), do: ["I", Integer.to_string(n), 0]
  defp encode(bin) when is_binary(bin), do: ["B", Integer.to_string(byte_size(bin)), 0, bin]

  defp encode(list) when is_list(list) do
    ["L", Integer.to_string(length(list)), 0 | Enum.map(list, &encode/1)]
  end

  defp encode(tuple) when is_tuple(tuple) do
    ["T", Integer.to_string(tuple_size(tuple)), 0 | Enum.map(Tuple.to_list(tuple), &encode/1)]
  end

  defp params(ty), do: ty |> arity(0) |> then(&Enum.map(0..(&1 - 1)//1, fn i -> "x#{i}" end))

  defp arity({:pi, _, _, _, b}, n), do: arity(b, n + 1)
  defp arity(_, n), do: n

  defp library do
    case :persistent_term.get(@key, nil) do
      nil ->
        lib = load()
        :persistent_term.put(@key, lib)
        lib

      lib ->
        lib
    end
  end

  defp load do
    books = %{prelude: Prelude.book()}

    books =
      for {src, _, _} <- @prims, src != :prelude, reduce: books do
        acc -> Map.put_new_lazy(acc, src, fn -> parse_std(src) end)
      end

    prims =
      Map.new(@prims, fn {src, name, elixir} ->
        {ty, body} = erased_db(books, src, name)
        {name, {ty, body, elixir}}
      end)

    verify_pins!(prims)

    helpers =
      Map.new(@helpers, fn name ->
        {ty, body} = erased_db(books, "word.muro", name)

        if digest({ty, body}) != Map.fetch!(@helper_pins, name) do
          raise ArgumentError, drift_message(name)
        end

        {name, {ty, body}}
      end)

    {data, ctors} = snapshot(books)
    %{prims: prims, helpers: helpers, data: data, ctors: ctors}
  end

  defp erased_db(books, src, name) do
    decl = books |> Map.fetch!(src) |> Grade.erase_book() |> Enum.find(&(&1[:name] == name))
    {:ok, ty} = Ast.to_db(decl.type)
    {:ok, body} = Ast.to_db(decl.body)
    {ty, body}
  end

  # First declaration in prelude, then le, ord, and word, wins. The
  # fingerprint is the erased de Bruijn data declaration. A user data
  # type is pinned only when it is that declaration.
  defp snapshot(books) do
    [:prelude, "le.muro", "ord.muro", "word.muro"]
    |> Enum.reduce({%{}, %{}}, fn src, acc ->
      book = books |> Map.fetch!(src) |> Grade.erase_book()

      Enum.reduce(book, acc, fn
        %{kind: :data, name: name} = d, {data, ctors} ->
          {:ok, db} = Ast.data_to_db(d)
          data = Map.put_new(data, name, data_fp_db(db))

          ctors =
            Enum.reduce(db.ctors, ctors, fn c, cs ->
              Map.put_new(cs, c.name, name)
            end)

          {data, ctors}

        _, acc ->
          acc
      end)
    end)
  end

  defp parse_std(name) do
    {:ok, source} = Std.source(name)
    {:ok, book} = Parser.parse(source)
    book
  end
end
