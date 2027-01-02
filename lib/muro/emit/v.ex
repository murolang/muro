defmodule Muro.Emit.V do
  @moduledoc """
  V image of a book.

  One file, one `module` clause, no third-party V module. Data, runs,
  and session steppers are emitted. Spec, evidence, a conformance, and
  a meeting are omitted when a run, a data type, or a session is
  present. A choreography, a keyed family, or a temporal formula is
  refused. `Nat` is a checked `u64`. A slice shares its bytes. A run
  that builds bytes appends to a caller `mut []u8`.

  Each run carries `// alloc: none` or `// alloc: boxed <type>`.

  `contracts: true` adds `requires` and `ensures` from proved evidence
  when the emitted body is a straight return that `v verify` checks.
  A bounded search keeps the requires lines only when a concrete
  assignment of the parameters makes every one true. When it finds
  none, that run is emitted without a contract. A `noti` of a `U8`
  is omitted: V promotes `~` of a `u8` or a `u16` to a signed int.
  The default omits them.
  """

  alias Muro.Emit.V.Contracts
  alias Muro.Emit.V.Pure
  alias Muro.Emit.V.Session

  @keywords ~w(
    as asm assert atomic break const continue defer else enum false fn for go
    goto if import in interface is lock match module mut none or pub return
    rlock select shared sizeof static struct true type typeof union unsafe
    volatile __global __offsetof map chan spawn dump nil it result implements
    embed sql
  )

  @primitives ~w(
    bool u8 u16 u32 u64 i8 i16 i32 i64 int f32 f64 string rune byte isize usize
    any void char pointer
  )

  @forbidden MapSet.new(@keywords ++ @primitives)

  @doc false
  def forbidden, do: @forbidden

  @doc false
  def type_base(name) when is_binary(name) do
    case name do
      <<c, _::binary>> when c in ?A..?Z -> name
      <<c, rest::binary>> when c in ?a..?z -> <<c - 32, rest::binary>>
      _ -> "T" <> name
    end
  end

  @doc false
  def fn_base(name) when is_binary(name) do
    name
    |> String.to_charlist()
    |> Enum.map_join(fn
      c when c in ?A..?Z -> "_" <> <<c + 32>>
      c -> <<c>>
    end)
  end

  @doc false
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) and is_list(opts) do
    case Muro.Emit.BufRefuse.prepare(book, :v) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        render_f32(book, path, opts)
    end
  end

  defp render_f32(book, path, opts) do
    case Muro.Emit.F32Refuse.prepare(book, :v) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case render_book(book, path, opts) do
          {:ok, src} -> {:ok, Muro.Emit.F32Refuse.banner(:v, notes) <> src}
          other -> other
        end
    end
  end

  defp render_book(book, path, opts) when is_list(book) and is_binary(path) and is_list(opts) do
    module = Keyword.get(opts, :module)
    facts = contract_facts(book, opts)

    with :ok <- check_module(module) do
      book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

      with :ok <- Muro.Fail.refuse_emit(book),
           :ok <- refuse_kinds(book),
           {:ok, source} <- compile(book, path, module, facts) do
        {:ok, source}
      end
    end
  end

  defp contract_facts(book, opts) do
    case Keyword.get(opts, :contracts, false) do
      true -> Contracts.collect(book)
      %{} = facts -> facts
      _ -> nil
    end
  end

  @doc false
  def check_module(nil), do: :ok

  def check_module(name) when is_binary(name) do
    if name =~ ~r/^[a-z][a-z0-9_]*$/ and not MapSet.member?(@forbidden, name) do
      :ok
    else
      {:error, "v: module name"}
    end
  end

  def check_module(_), do: {:error, "v: module name"}

  @doc """
  The module clause for a book stem.

  Lowercased. A character outside `[a-z0-9_]` becomes `_`. A leading
  digit gains an `m_` prefix. A V keyword or a primitive type gains `_k`.
  """
  def module_of(path) when is_binary(path) do
    base =
      path
      |> Path.basename(".muro")
      |> String.downcase()
      |> String.replace(~r/[^a-z0-9_]/, "_")
      |> String.replace(~r/_+/, "_")
      |> String.trim("_")

    base = if base == "" or base =~ ~r/^[0-9]/, do: "m_" <> base, else: base
    if MapSet.member?(@forbidden, base), do: base <> "_k", else: base
  end

  defp refuse_kinds(book) do
    case Enum.find(book, &(Map.get(&1, :kind) in [:choreography, :family, :temporal])) do
      nil -> refuse_lone_witness(book)
      %{kind: kind, name: name} -> {:error, "v: #{construct(kind)} in #{name}"}
    end
  end

  defp refuse_lone_witness(book) do
    live =
      Enum.any?(book, fn decl ->
        Map.get(decl, :kind) == :session or Muro.Emit.QuotientRaw.user_data?(decl) or
          Map.get(decl, :mode) == :run
      end)

    if live do
      :ok
    else
      case Enum.find(book, &(Map.get(&1, :kind) in [:conform, :meet])) do
        nil -> :ok
        %{kind: kind, name: name} -> {:error, "v: #{construct(kind)} in #{name}"}
      end
    end
  end

  defp construct(:choreography), do: "choreography"
  defp construct(:family), do: "keyed family"
  defp construct(:temporal), do: "temporal formula"
  defp construct(:conform), do: "conformance"
  defp construct(:meet), do: "meeting"

  defp compile(book, path, module, facts) do
    module = module || module_of(path)

    with {:ok, pure} <- Pure.compile(book, facts),
         {:ok, session} <- Session.compile(book, path, pure.used) do
      if pure.empty and session == "" do
        {:error, "#{Path.basename(path)} has no run to emit"}
      else
        {:ok, assemble(module, path, pure, session)}
      end
    end
  end

  defp assemble(module, path, pure, session) do
    vsn = Application.spec(:muro, :vsn) |> to_string()
    base = Path.basename(path)

    parts =
      [
        "// Code generated by muro #{vsn}. DO NOT EDIT.",
        book_comment(base, pure),
        "module #{module}",
        pure.consts,
        pure.runtime,
        pure.data,
        pure.helpers,
        pure.funs,
        session
      ]
      |> Enum.reject(&(&1 == ""))

    Enum.join(parts, "\n\n") <> "\n"
  end

  defp book_comment(base, pure) do
    line = "// #{base}"

    if Map.get(pure, :contracted, false) do
      line <>
        "\n// This module uses requires and ensures. It needs a V that accepts them. Check it with v verify."
    else
      line
    end
  end
end
