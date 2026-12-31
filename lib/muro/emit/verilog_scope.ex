defmodule Muro.Emit.VerilogScope do
  @moduledoc false

  # Refusal formatting for `--backend verilog` (Slice 1 combinational fragment).
  # Every out-of-fragment run is refused by name with `verilog:scope: run NAME: REASON`.

  @generic "outside the combinational Verilog fragment"

  def line(name, reason) when is_binary(name) do
    reason = one_line(clause(reason))

    if String.starts_with?(reason, "verilog:scope") do
      reason
    else
      "verilog:scope: run #{name}: #{reason}"
    end
  end

  def clause(text) when is_binary(text), do: one_line(text)
  def clause(:scope), do: @generic
  def clause(_), do: @generic

  def word_name(:u8), do: "U8"
  def word_name(:u32), do: "U32"
  def word_name(:u64), do: "U64"
  def word_name(:i64), do: "I64"
  def word_name(other), do: to_string(other)

  def f32_op({:flit, _}), do: "literal"
  def f32_op(op) when is_atom(op), do: Atom.to_string(op)
  def f32_op(op), do: to_string(op)

  defp one_line(text) do
    text |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()
  end
end
