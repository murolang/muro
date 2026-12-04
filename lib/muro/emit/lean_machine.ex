defmodule Muro.Emit.Lean.Machine do
  @moduledoc false

  alias Muro.Emit.Lean.Name

  @cap 96

  @doc false
  def cap, do: @cap

  @doc false
  def claim(base, used) do
    {raw, used} = Name.claim(base, used)
    {Name.ident(raw), used}
  end

  @doc false
  # `equations` are `lhs = rhs` strings. At most `cap` of them become one
  # `decide` theorem. A larger finite matrix keeps one `rfl` example per
  # accepted step and names the size. An empty list emits nothing.
  def matrix(name, equations, comment) when is_list(equations) and is_binary(comment) do
    cond do
      equations == [] ->
        ""

      length(equations) <= @cap ->
        body =
          equations
          |> Enum.map(&("(" <> decidable_eq(&1) <> ")"))
          |> Enum.join("\n  ∧ ")

        "theorem #{name} :\n  #{body} := by decide\n"

      true ->
        legal = Enum.filter(equations, &String.contains?(&1, "= .ok "))

        examples =
          Enum.map_join(legal, "\n", fn eq -> "example : #{eq} := by rfl" end)

        note =
          "-- #{comment}: #{length(equations)} pairs, so the full matrix is not a decide theorem.\n"

        note <> examples <> if(examples == "", do: "", else: "\n")
    end
  end

  @doc false
  def bools(name, equations) when is_list(equations) do
    matrix(name, equations, name)
  end

  @doc false
  # Accepted steps only, with the full pair count named in the comment.
  def skipped(_name, equations, total, comment) when is_list(equations) and is_integer(total) do
    examples = Enum.map_join(equations, "\n", fn eq -> "example : #{eq} := by rfl" end)
    note = "-- #{comment}: #{total} pairs, so the full matrix is not a decide theorem.\n"
    note <> examples <> if(examples == "", do: "", else: "\n")
  end

  # `decide` has no `DecidableEq` instance for `Except`. A `Bool` match
  # reduces, and `rfl` still checks the equality on an accepted step.
  defp decidable_eq(eq) do
    case String.split(eq, " = ", parts: 2) do
      [lhs, rhs] -> "(match #{lhs} with | #{rhs} => true | _ => false) = true"
      _ -> eq
    end
  end

  @doc false
  def ctor_used do
    MapSet.new(Name.keywords() ++ Name.inductive_aux())
  end

  @doc false
  # Constructors of one inductive may reuse a short name another
  # inductive already used (`Tree.leaf` and `Bush.leaf`). They still
  # avoid a name already claimed at the top level (a run, a type, a
  # helper, or a Lean core name).
  def ctor_set(used) when is_struct(used, MapSet) do
    MapSet.union(ctor_used(), used)
  end

  @doc false
  def remember(used, idents) when is_list(idents) do
    Enum.reduce(idents, used, fn
      nil, acc -> acc
      ident, acc -> MapSet.put(acc, Name.raw(ident))
    end)
  end
end
