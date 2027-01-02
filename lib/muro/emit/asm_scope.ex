defmodule Muro.Emit.AsmScope do
  @moduledoc false

  # A refusal stays `asm:scope` and names the run plus the check that failed.
  # `{:scope, {:call, name}}` is not a user-facing reason: the caller is a
  # reference to `name`, and `name` carries the reason.

  @generic "outside the Cortex-M0 fragment"

  def line(name, reason) when is_binary(name) do
    reason = one_line(clause(reason))

    if String.starts_with?(reason, "asm:scope") do
      reason
    else
      "asm:scope: run #{name}: #{reason}"
    end
  end

  def reason(:scope), do: @generic
  def reason({:scope, thrown}), do: clause(thrown)
  def reason(other), do: clause(other)

  def clause({:call, name}) when is_binary(name), do: "call of #{name} is outside the fragment"
  def clause(text) when is_binary(text), do: one_line(text)
  def clause(:scope), do: @generic
  def clause(_), do: @generic

  def scope_throw(:throw, :scope), do: {:ok, :scope}
  def scope_throw(:throw, {:scope, _} = thrown), do: {:ok, thrown}
  def scope_throw(_kind, _reason), do: :no

  def layout(:nat), do: "has layout Nat"
  def layout(:i64), do: "has layout I64"
  def layout(:f32), do: "has layout F32"
  def layout(:string), do: "has layout String"
  def layout(:unit), do: "has layout Unit"
  def layout(:opaque), do: "has layout opaque"
  def layout(:erased), do: "has an erased layout"
  def layout({:pair, _, _}), do: "has layout pair"
  def layout({:stream, _}), do: "has layout stream"
  def layout({:fn, _, _}), do: "has layout function"
  def layout({:data, name}), do: "type #{name} has no protocol layout"

  def layout({:data, name, args}) when is_list(args) do
    if Enum.any?(args, &buf_lay?/1), do: "Buf", else: "type #{name} has no protocol layout"
  end

  def layout({:buf, _}), do: "Buf"
  def layout(_), do: "has no protocol layout"

  def layout_name(:nat), do: "Nat"
  def layout_name(:i64), do: "I64"
  def layout_name(:f32), do: "F32"
  def layout_name(:string), do: "String"
  def layout_name(:unit), do: "Unit"
  def layout_name(:opaque), do: "opaque"
  def layout_name(:erased), do: "an erased layout"
  def layout_name(:slice), do: "Slice"
  def layout_name(:u8), do: "U8"
  def layout_name(:u32), do: "U32"
  def layout_name(:u64), do: "U64"
  def layout_name(:wbool), do: "WBool"
  def layout_name({:pair, _, _}), do: "a pair"
  def layout_name({:stream, _}), do: "a stream"
  def layout_name({:fn, _, _}), do: "a function"
  def layout_name({:data, name}), do: name

  def layout_name({:data, name, args}) when is_list(args) do
    if Enum.any?(args, &buf_lay?/1), do: "Buf", else: name
  end

  def layout_name({:buf, _}), do: "Buf"
  def layout_name({:opt, p}), do: "Opt of #{layout_name(p)}"
  def layout_name(_), do: "a value with no protocol layout"

  defp buf_lay?({:buf, _}), do: true
  defp buf_lay?({:pair, a, b}), do: buf_lay?(a) or buf_lay?(b)
  defp buf_lay?({:opt, a}), do: buf_lay?(a)
  defp buf_lay?({:stream, a}), do: buf_lay?(a)
  defp buf_lay?({:fn, a, b}), do: buf_lay?(a) or buf_lay?(b)
  defp buf_lay?({:data, _name, args}) when is_list(args), do: Enum.any?(args, &buf_lay?/1)
  defp buf_lay?(_), do: false

  def word(:u8), do: "U8"
  def word(:u32), do: "U32"
  def word(:u64), do: "U64"
  def word(:i64), do: "I64"
  def word(other), do: layout_name(other)

  def open_nat(k), do: "#{word(k)} of an open Nat has no Cortex-M0 lowering"
  def open_shift(k), do: "#{word(k)} shift amount is not a closed numeral"

  def cast_reason(src, k),
    do: "#{word(k)} cast from #{layout_name(src)} has no Cortex-M0 lowering"

  def bcat_non_bytes, do: "bytesCat requires a Bytes or Slice result"

  def term({:bcat, _, _}), do: bcat_non_bytes()
  def term({:bunc, _}), do: "sliceUncons has no Cortex-M0 lowering"
  def term({:sbytes, _}), do: "strBytes of an open string has no Cortex-M0 lowering"
  def term({:wrd, _, :ton, _}), do: "toNat has no Cortex-M0 lowering"
  def term({:wrd, k, {:of, k}, _}), do: open_nat(k)
  def term({:wrd, k, op, _}) when op in [:shl, :shr], do: open_shift(k)
  def term({:wrd, k, op, _}), do: "#{word(k)} #{op_name(op)} has no Cortex-M0 lowering"
  def term({:stream, _, _, _}), do: "a stream has no Cortex-M0 lowering"
  def term({:str, _}), do: "a string has no Cortex-M0 lowering"
  def term({:scat, _, _}), do: "string concatenation has no Cortex-M0 lowering"
  def term({:pair, _, _}), do: "a pair has no Cortex-M0 lowering"

  def term(tm) when is_tuple(tm) and elem(tm, 0) == :letp,
    do: "a let of a pair has no Cortex-M0 lowering"

  def term({:lam, _, _, _, _}), do: "a lambda has no Cortex-M0 lowering"
  def term({:f32, {:flit, _}, _}), do: "an F32 literal has no Cortex-M0 lowering"
  def term({:f32, op, _}), do: "F32 #{op} has no Cortex-M0 lowering"
  def term({:flit, _}), do: "an F32 literal has no Cortex-M0 lowering"
  def term({:with_buf, _, _, _, _, _, _}), do: "Buf"
  def term({:buf_len, _}), do: "Buf"
  def term({:buf_get, _, _}), do: "Buf"
  def term({:buf_set, _, _, _}), do: "Buf"
  def term({:buf_swap, _, _, _}), do: "Buf"
  def term(tm) when is_tuple(tm), do: "#{elem(tm, 0)} has no Cortex-M0 lowering"
  def term(tm) when is_atom(tm), do: "#{tm} has no Cortex-M0 lowering"
  def term(_), do: @generic

  def f32_no_fpu(cpu \\ :cortex_m0) do
    "has layout F32 (target #{cpu_name(cpu)} has no FPU; use --asm-cpu cortex-m4f or cortex-m7)"
  end

  def f32_op_no_fpu(op, cpu \\ :cortex_m0) do
    op_label =
      case op do
        {:flit, _} -> "literal"
        other -> to_string(other)
      end

    "F32 #{op_label} requires an FPU target (#{cpu_name(cpu)} has no FPU; use --asm-cpu cortex-m4f or cortex-m7)"
  end

  def cpu_name(:cortex_m0), do: "cortex-m0"
  def cpu_name(:cortex_m4), do: "cortex-m4"
  def cpu_name(:cortex_m4f), do: "cortex-m4f"
  def cpu_name(:cortex_m7), do: "cortex-m7"
  def cpu_name(other), do: to_string(other)

  defp op_name(:div), do: "division"
  defp op_name(:rem), do: "remainder"
  defp op_name(:add), do: "addition"
  defp op_name(:sub), do: "subtraction"
  defp op_name(:mul), do: "multiplication"
  defp op_name(:cadd), do: "checked addition"
  defp op_name(:csub), do: "checked subtraction"
  defp op_name(:cmul), do: "checked multiplication"
  defp op_name(:not), do: "not"
  defp op_name(:and), do: "and"
  defp op_name(:or), do: "or"
  defp op_name(:xor), do: "xor"
  defp op_name(:eq), do: "equality"
  defp op_name(:lt), do: "comparison"
  defp op_name(:le), do: "comparison"
  defp op_name(:some), do: "wsome"
  defp op_name(:none), do: "wnone"
  defp op_name({:cast, _}), do: "cast"
  defp op_name({:of, _}), do: "conversion"
  defp op_name({:lit, _, _}), do: "literal"
  defp op_name(true), do: "literal"
  defp op_name(false), do: "literal"
  defp op_name(other), do: to_string(other)

  defp one_line(text) do
    text |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()
  end
end
