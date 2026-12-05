defmodule Muro.WordLaw do
  @moduledoc false

  # The same cases as agda/Muro/WordLaw.agda `decide`. The goal is
  # matched as written. A constant is a word literal or ofNat of a
  # closed numeral (zero, successor, or a decimal) whose residue is
  # the identity. Subterms are compared as written. Agda has no
  # decimal numeral; the checker keeps `{:nat, n}`, so both spellings
  # are one closed numeral here.

  alias Muro.Word

  @shape "wlaw accepts associativity, commutativity, and left and right identity of addi, muli, andi, ori, and xori at U8, U32, U64, and I64"
  @laws [:add, :mul, :and, :or, :xor]

  @doc """
  `:ok` when `goal` is one wrapping word law. Otherwise `{:error, message}`.
  """
  def accept(goal) do
    case goal do
      {:idt, ty, lhs, rhs} ->
        case goal_kind(ty) do
          {:ok, k} ->
            if law_at?(k, lhs, rhs), do: :ok, else: {:error, @shape}

          :error ->
            {:error, @shape}
        end

      _ ->
        {:error, @shape}
    end
  end

  defp goal_kind(:i64), do: {:ok, :i64}

  defp goal_kind({:word, {:ty, k}, []}) when k in [:u8, :u32, :u64], do: {:ok, k}

  defp goal_kind(_), do: :error

  defp law_at?(k, lhs, rhs) do
    assoc?(lhs, rhs) or comm?(lhs, rhs) or id_l?(k, lhs, rhs) or id_r?(k, lhs, rhs)
  end

  defp law?(op), do: op in @laws

  defp assoc?(
         {:word, op, [{:word, op1, [x, y]}, z]},
         {:word, op2, [x2, {:word, op3, [y2, z2]}]}
       ) do
    law?(op) and op == op1 and op == op2 and op == op3 and x == x2 and y == y2 and z == z2
  end

  defp assoc?(_, _), do: false

  defp comm?({:word, op, [x, y]}, {:word, op2, [y2, x2]}) do
    law?(op) and op == op2 and x == x2 and y == y2
  end

  defp comm?(_, _), do: false

  defp id_l?(k, {:word, op, [c, x]}, rhs), do: id_check(k, op, c, x, rhs)
  defp id_l?(_, _, _), do: false

  defp id_r?(k, {:word, op, [x, c]}, rhs), do: id_check(k, op, c, x, rhs)
  defp id_r?(_, _, _), do: false

  defp id_check(k, op, c, x, rhs) do
    case id_const(op, k) do
      {:ok, v} -> const?(k, v, c) and x == rhs
      :error -> false
    end
  end

  defp id_const(:add, _), do: {:ok, 0}
  defp id_const(:mul, _), do: {:ok, 1}
  defp id_const(:and, k), do: {:ok, Word.modulus(k) - 1}
  defp id_const(:or, _), do: {:ok, 0}
  defp id_const(:xor, _), do: {:ok, 0}
  defp id_const(_, _), do: :error

  defp const?(k, c, {:word, {:lit, k2, n}, []}) when is_integer(n) and n >= 0 do
    k2 == k and rem(n, Word.modulus(k)) == c
  end

  defp const?(k, c, {:word, {:of, k2}, [t]}) do
    case closed_nat(t) do
      {:ok, m} -> k2 == k and rem(m, Word.modulus(k)) == c
      :error -> false
    end
  end

  defp const?(_, _, _), do: false

  defp closed_nat(:ze), do: {:ok, 0}

  defp closed_nat({:su, t}) do
    case closed_nat(t) do
      {:ok, m} -> {:ok, m + 1}
      :error -> :error
    end
  end

  defp closed_nat({:nat, n}) when is_integer(n) and n >= 0, do: {:ok, n}
  defp closed_nat(_), do: :error
end
