defmodule Muro.EmitVLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  # Resolved when this file is compiled. Both values are read together
  # so a present v does not drop the environment check as unused.
  @v System.find_executable("v")
  @require System.get_env("MURO_REQUIRE_V") == "1"
  @mode (case {@v, @require} do
           {nil, true} -> :fail
           {nil, false} -> :skip
           {_bin, _} -> :run
         end)

  if @mode == :skip do
    @moduletag skip: "v is not available"
  end

  if @mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_V=1 but v was not found on PATH")
    end
  end

  @mod 18_446_744_073_709_551_616
  @min_i -9_223_372_036_854_775_808

  test "half and plus agree with the evaluator, including under -gc none" do
    cases = [
      {"half(u64(0))", "half", [{:nat, 0}]},
      {"half(u64(1))", "half", [{:nat, 1}]},
      {"half(u64(4))", "half", [{:nat, 4}]},
      {"half(u64(7))", "half", [{:nat, 7}]},
      {"plus(u64(2), u64(3))", "plus", [{:nat, 2}, {:nat, 3}]}
    ]

    dir = emit_book!("examples/half_ok.muro", "half_ok.muro")
    funs = open_funs!("examples/half_ok.muro")
    write_asserts!(dir, "half_ok", cases, funs)
    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(dir, ["-cc", "gcc", "-gc", "none", "-prod", "test", "."])
  end

  test "checked I64 edges agree with the evaluator" do
    text = """
    def add : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → addc a b
    def sub : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → subc a b
    def mul : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → mulc a b
    def quo : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → divi a b
    """

    dir = emit_text!("words.muro", text)
    funs = open_text!("words.muro", text)
    minv = "i64(u64(9223372036854775808))"

    cases = [
      {"add(i64(-1), i64(1))", "add", [w(-1), w(1)]},
      {"add(i64(9223372036854775807), i64(1))", "add", [w(9_223_372_036_854_775_807), w(1)]},
      {"add(#{minv}, i64(-1))", "add", [w(@min_i), w(-1)]},
      {"add(#{minv}, #{minv})", "add", [w(@min_i), w(@min_i)]},
      {"add(i64(9223372036854775807), i64(0))", "add", [w(9_223_372_036_854_775_807), w(0)]},
      {"sub(#{minv}, i64(1))", "sub", [w(@min_i), w(1)]},
      {"sub(i64(0), i64(1))", "sub", [w(0), w(1)]},
      {"sub(i64(9223372036854775807), i64(-1))", "sub", [w(9_223_372_036_854_775_807), w(-1)]},
      {"mul(#{minv}, i64(-1))", "mul", [w(@min_i), w(-1)]},
      {"mul(i64(-1), #{minv})", "mul", [w(-1), w(@min_i)]},
      {"mul(i64(0), #{minv})", "mul", [w(0), w(@min_i)]},
      {"mul(i64(-2), i64(-3))", "mul", [w(-2), w(-3)]},
      {"mul(i64(9223372036854775807), i64(2))", "mul", [w(9_223_372_036_854_775_807), w(2)]},
      {"quo(i64(1), i64(0))", "quo", [w(1), w(0)]},
      {"quo(#{minv}, i64(-1))", "quo", [w(@min_i), w(-1)]},
      {"quo(i64(6), i64(2))", "quo", [w(6), w(2)]}
    ]

    write_asserts!(dir, "words", cases, funs)
    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "Nat overflow panics" do
    text = """
    def boom : run Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n
    """

    dir = emit_text!("boom.muro", text)
    src = File.read!(Path.join(dir, "boom.v"))
    src = String.replace(src, "module boom\n", "module main\n", global: false)

    File.write!(Path.join(dir, "boom.v"), """
    #{src}
    fn main() {
    \tprintln(boom(u64(18446744073709551615)))
    }
    """)

    v!(dir, ["-cc", "gcc", "-prod", "-o", "boom", "boom.v"])
    {out, code} = System.cmd(Path.join(dir, "boom"), [], stderr_to_stdout: true)
    assert code != 0
    assert out =~ "muro Nat overflow"
  end

  defp write_asserts!(dir, mod, cases, funs) do
    body =
      Enum.map_join(cases, "\n", fn {call, name, args} ->
        line(call, ev!(funs, name, args))
      end)

    File.write!(Path.join(dir, "#{mod}_test.v"), """
    module #{mod}
    fn test_agrees() {
    #{body}
    }
    """)
  end

  defp line(call, {:nat, n}), do: "\tassert #{call} == u64(#{n})"

  defp line(call, :none), do: "\tassert #{call}.ok == false"

  defp line(call, {:some, {:word, :i64, n}}) do
    "\tassert #{call}.ok\n\tassert #{call}.val == i64(#{signed_i64(n)})"
  end

  defp line(call, other), do: flunk("no V line for #{call}: #{inspect(other)}")

  defp w(n) when n < 0, do: {:word, :i64, n + @mod}
  defp w(n), do: {:word, :i64, n}

  defp signed_i64(n) do
    n = rem(n, @mod)
    n = if n < 0, do: n + @mod, else: n
    if n >= 9_223_372_036_854_775_808, do: n - @mod, else: n
  end

  defp emit_book!(rel, name) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.cp!(rel, path)
    assert {:ok, [file]} = Muro.emit_v(path)
    assert File.regular?(file)
    dir
  end

  defp emit_text!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    assert {:ok, [file]} = Muro.emit_v(path)
    assert File.regular?(file)
    dir
  end

  defp open_funs!(path), do: open_book!(elem(Muro.Load.file(path), 1))

  defp open_text!(name, text) do
    path = Path.join(fresh!(), name)
    File.write!(path, text)
    {:ok, book} = Muro.Load.file(path)
    open_book!(book)
  end

  defp open_book!(book) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    Enum.map(funs, &Muro.IR.normalize_fun/1)
  end

  defp ev!(funs, name, args) do
    case Muro.IR.Eval.call(funs, name, args) do
      {:ok, value} -> value
      {:error, reason} -> flunk("eval #{name} #{inspect(args)}: #{inspect(reason)}")
    end
  end

  defp vtest!(dir, args), do: v!(dir, args)

  defp v!(dir, args) do
    {out, code} = System.cmd(@v, args, cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-v-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
