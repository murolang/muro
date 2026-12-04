defmodule Muro.Emit.Lean.Name do
  @moduledoc false

  # Lean 4 spelling of a source name. A name that is a plain identifier
  # and not a keyword stays. Anything else is written between « and »,
  # which Lean reads as one atomic name component, so `size-t2` is
  # `«size-t2»` and is the same name the book wrote. « and » themselves,
  # and a control character, become `_`.

  @keywords ~w(abbrev at attribute axiom break by calc catch class continue decreasing_by def deriving do else end example export extends finally for from fun have hiding if import in inductive infix infixl infixr instance let local macro match mutual namespace noncomputable nomatch nofun notation obtain opaque open partial prefix private protected rec return section set_option show structure suffices syntax termination_by then theorem try universe unless unsafe variable where with mut Type Prop Sort λ fun)

  # Names the emitted file refers to by their bare spelling. A book type
  # with one of these names is renamed, so the emitted code keeps the
  # Lean meaning.
  @core ~w(Nat Int Unit Bool Option String ByteArray UInt8 UInt16 UInt32 UInt64 Int64 Prod Except Array Char List Fin Repr BEq DecidableEq Inhabited Decidable Eq true false some none id default panic decide pure)

  # Names Lean derives for every inductive type. A constructor with one
  # of these names would collide with the generated declaration.
  @inductive_aux ~w(rec recOn casesOn noConfusion noConfusionType below brecOn binductionOn ibelow ctorIdx toCtorIdx ctorElim ctorElimType mk sizeOf_spec)

  @doc false
  def keywords, do: @keywords

  @doc false
  def core, do: @core

  @doc false
  def inductive_aux, do: @inductive_aux

  @doc false
  def ident(name) when is_binary(name) do
    cond do
      name =~ ~r/^[A-Za-z_][A-Za-z0-9_']*$/ and name not in @keywords and name != "_" ->
        name

      true ->
        clean = String.replace(name, ~r/[«»\x00-\x1f\x7f]/u, "_")
        "«" <> clean <> "»"
    end
  end

  @doc false
  # The first of `base`, `base_2`, `base_3`, … not in `used`.
  def claim(base, used) when is_binary(base) do
    if MapSet.member?(used, base) do
      claim_n(base, used, 2)
    else
      {base, MapSet.put(used, base)}
    end
  end

  defp claim_n(base, used, n) do
    cand = base <> "_" <> Integer.to_string(n)

    if MapSet.member?(used, cand) do
      claim_n(base, used, n + 1)
    else
      {cand, MapSet.put(used, cand)}
    end
  end

  @doc false
  # UpperCamel of a file stem: `keyed-release` is `KeyedRelease`.
  def camel(source) when is_binary(source) do
    parts =
      source
      |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
      |> Enum.map(fn part ->
        {first, rest} = String.split_at(part, 1)
        String.upcase(first) <> rest
      end)

    base = if parts == [], do: "Book", else: Enum.join(parts)
    base = if base =~ ~r/^[0-9]/, do: "Muro" <> base, else: base
    if base in @keywords or base in @core, do: base <> "Book", else: base
  end

  @doc false
  # A namespace is one or more dotted segments. Each segment is a plain
  # identifier that is not a keyword.
  def namespace?(name) when is_binary(name) and name != "" do
    segs = String.split(name, ".")

    Enum.all?(segs, fn seg ->
      seg =~ ~r/^[A-Za-z_][A-Za-z0-9_']*$/ and seg not in @keywords and seg != "_"
    end)
  end

  def namespace?(_), do: false

  @doc false
  def raw("«" <> rest), do: String.trim_trailing(rest, "»")
  def raw(s) when is_binary(s), do: s

  @doc false
  # A Lean string literal. Printable text stays. A control character is
  # an escape. Lean source is UTF-8, so other scalars are written raw.
  def string_lit(bin) when is_binary(bin) do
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
        <<c::utf8>> -> "\\u" <> String.pad_leading(Integer.to_string(c, 16), 4, "0")
      end)

    "\"" <> body <> "\""
  end
end
