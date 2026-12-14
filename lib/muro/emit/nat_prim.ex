defmodule Muro.Emit.NatPrim do
  @moduledoc """
  Library `Nat` runs whose Elixir body is the host integer operation.

  A `Nat` is a non-negative integer in emitted Elixir, so the checked
  recursion of `plus` would still take one call per unit. A run whose
  name, type, and body are exactly a library definition's is emitted as
  the integer operation that definition computes. A file that redefines
  the name, or a mutant of the body, is not that definition and keeps the
  emitted recursion.

  The replacement is trusted: the emitted body is not the checked term.
  `agda/Muro/NatPrim.agda` proves, under `--safe --without-K`, that each operation
  below, read over ℤ, equals a clause-for-clause transcription of its
  library definition at every natural number. `times` is the product.
  `quot` and `rem` are quotient and remainder, and both are `0` when the
  divisor is `0`. Each bundled definition's de Bruijn type and body is
  pinned here, and so are the helper runs `quotGo` and `remGo` that
  `quot` and `rem` call. An edit of the prelude or standard library fails
  loudly and points at that transcription. Elixir integer arithmetic
  being ℤ arithmetic, and the guard that admits only non-negative
  integers, remain the trust. The checker uses the same pins for a closed
  application. `test/muro_emit_nat_test.exs` compares each operation with
  the emitted recursion as a regression test, and checks the pins.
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
  body, otherwise `:error`. `params` are the Elixir parameter names.
  """
  def body(%{name: name, type: ty, body: body}) do
    with {:ok, {lib_ty, lib_body, src}} <- Map.fetch(library(), name),
         {:ok, ^lib_ty} <- Ast.to_db(ty),
         {:ok, ^lib_body} <- Ast.to_db(body) do
      {:ok, params(lib_ty), src}
    else
      _ -> :error
    end
  end

  def body(_decl), do: :error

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

  The pin is `body/1`. This only names the operation that pinned Elixir
  source already is.
  """
  def op(decl) do
    case body(decl) do
      {:ok, _params, src} ->
        case prim_op(src) do
          nil -> :error
          op -> {:ok, op}
        end

      :error ->
        :error
    end
  end

  @doc """
  `op/1` for a declaration whose type and body are already de Bruijn,
  which is how the checker stores a book. A named declaration uses
  `op/1`, and `to_db` on a de Bruijn term is not that conversion.
  """
  def op_db(%{name: name, type: ty, body: body}) do
    ty = Grade.erase(ty)
    body = Grade.erase(body)

    case Map.fetch(library(), name) do
      {:ok, {^ty, ^body, src}} ->
        case prim_op(src) do
          nil -> :error
          op -> {:ok, op}
        end

      _ ->
        :error
    end
  end

  def op_db(_decl), do: :error

  @doc """
  `op/1` for the declaration in `book` named `name`, or `:error`.
  """
  def op_of(name, book) when is_binary(name) and is_list(book) do
    case Enum.find(book, fn d ->
           Map.get(d, :name) == name and is_map_key(d, :type) and is_map_key(d, :body)
         end) do
      nil -> :error
      decl -> op(decl)
    end
  end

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
        {alays, aret} = sig_lays(book, ty, [], slot?)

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
  end

  defp refine_fun(fun, _book, _slot?), do: fun

  defp host_lay(_lay, :nat), do: :nat
  defp host_lay(:opaque, :slot), do: :slot
  defp host_lay(lay, _mark), do: lay

  defp sig_lays(book, {:pi, q, a, _x, b}, acc, slot?) do
    if Grade.kernel_qty(q) == :erased do
      sig_lays(book, b, acc, slot?)
    else
      sig_lays(book, b, acc ++ [boundary_mark(book, a, slot?)], slot?)
    end
  end

  defp sig_lays(book, ret, acc, slot?), do: {acc, boundary_mark(book, ret, slot?)}

  defp boundary_mark(book, ty, slot?) do
    cond do
      nat_type?(book, ty, MapSet.new()) -> :nat
      slot? and type_param?(book, ty) -> :slot
      true -> :keep
    end
  end

  # A data parameter (`A`), not a spec alias and not a data type.
  # C stores that value in a `muro__slot`.
  defp type_param?(book, {:ann, e, _}), do: type_param?(book, e)
  defp type_param?(book, {:var, name}), do: type_param_name?(book, name)
  defp type_param?(book, {:def, name}), do: type_param_name?(book, name)
  defp type_param?(_book, _ty), do: false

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

  defp nat_type?(_book, :nat, _seen), do: true
  defp nat_type?(_book, {:var, "Nat"}, _seen), do: true
  defp nat_type?(_book, {:def, "Nat"}, _seen), do: true
  defp nat_type?(book, {:ann, e, _}, seen), do: nat_type?(book, e, seen)
  defp nat_type?(book, {:var, name}, seen), do: nat_alias_body?(book, name, seen)
  defp nat_type?(book, {:def, name}, seen), do: nat_alias_body?(book, name, seen)
  defp nat_type?(_book, _ty, _seen), do: false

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
  def verify_pins(), do: verify_pins(library())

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
  def verify_pins!(), do: verify_pins!(library())

  def verify_pins!(lib) when is_map(lib) do
    case verify_pins(lib) do
      :ok -> :ok
      {:error, message} -> raise ArgumentError, message
    end
  end

  @doc false
  def library_defs, do: library()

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

    lib =
      Map.new(@prims, fn {src, name, elixir} ->
        decl = books |> Map.fetch!(src) |> Grade.erase_book() |> Enum.find(&(&1[:name] == name))
        {:ok, ty} = Ast.to_db(decl.type)
        {:ok, body} = Ast.to_db(decl.body)
        {name, {ty, body, elixir}}
      end)

    verify_pins!(lib)
    verify_helpers!(books)
    lib
  end

  defp verify_helpers!(books) do
    book = books |> Map.fetch!("word.muro") |> Grade.erase_book()

    Enum.each(@helpers, fn name ->
      decl = Enum.find(book, &(&1[:name] == name))
      {:ok, ty} = Ast.to_db(decl.type)
      {:ok, body} = Ast.to_db(decl.body)

      if digest({ty, body}) != Map.fetch!(@helper_pins, name) do
        raise ArgumentError, drift_message(name)
      end
    end)
  end

  defp parse_std(name) do
    {:ok, source} = Std.source(name)
    {:ok, book} = Parser.parse(source)
    book
  end
end
