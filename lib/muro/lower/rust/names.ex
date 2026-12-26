defmodule Muro.Lower.Rust.Names do
  @moduledoc """
  Deterministic Rust-to-Muro identifier mapping.

  Rules:
  - Type names keep their PascalCase spelling with interior `_` folded to `-`.
  - Function, constant, and local variable names lowercase ASCII letters and
    fold interior `_` to `-` (leading and trailing `_` stay `_` so names never
    start or end with `-`).
  - Struct constructors are `mk-<kebab-struct>`.
  - Enum variant constructors are `<kebab-enum>-<kebab-variant>`.
  - Any mapped name that collides with a Muro keyword, built-in type, built-in
    operator, or prelude definition receives `-rs` (top-level) or `-v` (local).
  - Remaining collisions within the same scope receive `-2`, `-3`, ... in
    declaration order.
  """

  @prelude ~w(pred plus inj-suc plus_suc sym cong)

  @muro_reserved Muro.Words.lexicon()
                 |> Enum.map(&elem(&1, 0))
                 |> Kernel.++(@prelude)
                 |> Kernel.++(["unboxed", "_"])
                 |> MapSet.new()

  @doc "All Muro words that lowered identifiers must avoid."
  def reserved, do: @muro_reserved

  @doc "True when `name` is reserved in Muro."
  def reserved?(name) when is_binary(name), do: MapSet.member?(@muro_reserved, name)

  @doc "Convert a PascalCase or snake_case Rust name into kebab-case."
  def to_kebab(name) when is_binary(name) do
    name
    |> split_camel()
    |> String.downcase()
    |> fold_underscores()
  end

  @doc "Map a Rust type name (struct or enum) to a base Muro type name."
  def type_base(name) when is_binary(name) do
    base = fold_underscores(name)
    escape_reserved(base, "-rs")
  end

  @doc "Map a Rust struct name to its Muro constructor base name (`mk-<kebab>`)."
  def struct_ctor_base(struct_name) when is_binary(struct_name) do
    base = "mk-" <> trim_edge_underscores(to_kebab(struct_name))
    escape_reserved(base, "-rs")
  end

  @doc "Map a Rust enum and variant name to a Muro constructor base name (`<enum>-<variant>`)."
  def enum_ctor_base(enum_name, variant_name)
      when is_binary(enum_name) and is_binary(variant_name) do
    left = trim_edge_underscores(to_kebab(enum_name))
    right = trim_edge_underscores(to_kebab(variant_name))
    base = left <> "-" <> right
    escape_reserved(base, "-rs")
  end

  @doc "Map a Rust function or constant name to a base Muro definition name."
  def def_base(name) when is_binary(name) do
    base = name |> String.downcase() |> fold_underscores()
    escape_reserved(base, "-rs")
  end

  @doc "Map a Rust local variable or parameter name to a base Muro variable name."
  def var_base("_"), do: "_"

  def var_base(name) when is_binary(name) do
    base = name |> String.downcase() |> fold_underscores()
    escape_reserved(base, "-v")
  end

  @doc "Claim a free Muro name in `taken`, appending `-2`, `-3`, ... on collision."
  def claim(base, taken) when is_binary(base) do
    chosen =
      if MapSet.member?(taken, base) or reserved?(base) do
        bump(base, 2, taken)
      else
        base
      end

    {chosen, MapSet.put(taken, chosen)}
  end

  @doc "Claim a local Muro variable name avoiding `taken` and Muro reserved words."
  def claim_var("_", taken), do: {"_", taken}

  def claim_var(rust_name, taken) when is_binary(rust_name) do
    base = var_base(rust_name)

    chosen =
      if MapSet.member?(taken, base) or reserved?(base) do
        bump(base, 2, taken)
      else
        base
      end

    {chosen, MapSet.put(taken, chosen)}
  end

  defp bump(base, n, taken) do
    candidate = "#{base}-#{n}"

    if MapSet.member?(taken, candidate) or reserved?(candidate) do
      bump(base, n + 1, taken)
    else
      candidate
    end
  end

  defp escape_reserved(base, suffix) do
    if reserved?(base), do: base <> suffix, else: base
  end

  # Insert hyphens at PascalCase / camelCase boundaries:
  # `IntList` -> `Int-List`, `HTTPCode` -> `HTTP-Code`, `U64Pair` -> `U64-Pair`.
  defp split_camel(name) do
    name
    |> String.replace(~r/([A-Z]+)([A-Z][a-z])/, "\\1-\\2")
    |> String.replace(~r/([a-z0-9])([A-Z])/, "\\1-\\2")
  end

  # Fold `_` to `-` only when strictly inside the identifier (not leading and not trailing),
  # so identifiers never start or end with `-` (which could collide with `->`).
  defp fold_underscores(name) do
    {leading, rest} = take_leading_underscores(name)
    {mid, trailing} = take_trailing_underscores(rest)

    folded =
      mid
      |> String.replace("_", "-")
      |> String.replace(~r/-+/, "-")

    leading <> folded <> trailing
  end

  defp trim_edge_underscores(name) do
    trimmed = String.trim(name, "_")
    if trimmed == "", do: "u", else: trimmed
  end

  defp take_leading_underscores(<<"_", rest::binary>>) do
    {lead, tail} = take_leading_underscores(rest)
    {"_" <> lead, tail}
  end

  defp take_leading_underscores(s), do: {"", s}

  defp take_trailing_underscores(s) do
    rev = String.reverse(s)
    {trail_rev, mid_rev} = take_leading_underscores(rev)
    {String.reverse(mid_rev), trail_rev}
  end
end
