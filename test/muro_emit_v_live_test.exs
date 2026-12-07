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

  test "a session steps as its protocol says and keyword names run" do
    dir = emit_text!("ping.muro", "session ping := send Nat (recv Nat end)\n")

    File.write!(Path.join(dir, "ping_test.v"), """
    module ping
    fn test_session() {
    \tmut st := ping_init()
    \tr0 := ping_step(st, .recv, .nat, 0)
    \tassert r0.origin == .unexpected
    \tassert r0.state == st
    \tr1 := ping_step(st, .send, .unit, 0)
    \tassert r1.origin == .payload
    \tassert r1.state == st
    \tr2 := ping_step(st, .send, .nat, 0)
    \tassert r2.origin == .ok
    \tassert r2.action == .recv
    \tst = r2.state
    \tr3 := ping_step(st, .recv, .nat, 0)
    \tassert r3.origin == .ok
    \tassert r3.action == .done
    \tst = r3.state
    \tr4 := ping_step(st, .send, .nat, 0)
    \tassert r4.origin == .unexpected
    \tassert r4.state == st
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])

    text = """
    def go : run Π (select : Nat) → Nat := λ (select : Nat) → select
    def struct : run Π (lock : Nat) → Π (shared : Nat) → Nat :=
      λ (lock : Nat) → λ (shared : Nat) → lock
    def int : run Π (string : Nat) → Nat := λ (string : Nat) → suc string
    """

    kdir = emit_text!("kw.muro", text)
    funs = open_text!("kw.muro", text)

    cases = [
      {"go_k(u64(7))", "go", [{:nat, 7}]},
      {"struct_k(u64(3), u64(9))", "struct", [{:nat, 3}, {:nat, 9}]},
      {"int_k(u64(41))", "int", [{:nat, 41}]}
    ]

    write_asserts!(kdir, "kw", cases, funs)
    vtest!(kdir, ["-cc", "gcc", "-prod", "test", "."])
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

  @kinds [
    {"U8", :u8, 8, [0, 1, 2, 127, 128, 254, 255]},
    {"U32", :u32, 32,
     [0, 1, 2, 65_536, 2_147_483_647, 2_147_483_648, 4_294_967_294, 4_294_967_295]},
    {"U64", :u64, 64,
     [
       0,
       1,
       2,
       4_294_967_295,
       4_294_967_296,
       9_223_372_036_854_775_807,
       9_223_372_036_854_775_808,
       18_446_744_073_709_551_615
     ]},
    {"I64", :i64, 64,
     [0, 1, -1, 2, -2, -8, 4_294_967_296, 9_223_372_036_854_775_807, -9_223_372_036_854_775_808]}
  ]

  @plain [add: "addi", sub: "subi", mul: "muli", and: "andi", or: "ori", xor: "xori"]
  @opts [cadd: "addc", csub: "subc", cmul: "mulc", div: "divi", rem: "remi"]
  @cmps [eq: "eqi", lt: "lti", le: "lei"]

  test "every word operation agrees with the evaluator for each width" do
    funs_text = Enum.map_join(@kinds, "\n", fn {tn, _k, _w, _vals} -> word_defs(tn) end)
    dir = emit_text!("wordops.muro", funs_text)
    funs = open_text!("wordops.muro", funs_text)

    body =
      for {_tn, k, w, vals} <- @kinds,
          {op, shape} <- word_shapes(),
          do: word_test(funs, k, w, vals, op, shape)

    anchors = """
    fn test_anchors() {
    \tassert shri64(i64(-8), u64(1)) == i64(-4)
    \tassert shri64(i64(-1), u64(63)) == i64(-1)
    \tassert shri64(i64(-1), u64(64)) == i64(-1)
    \tassert shri64(i64(5), u64(64)) == i64(0)
    \tassert shlu8(u8(255), u64(8)) == u8(0)
    \tassert addu8(u8(255), u8(1)) == u8(0)
    \tassert subu64(u64(0), u64(1)) == u64(18446744073709551615)
    \tassert addi64(i64(9223372036854775807), i64(1)) == i64(u64(9223372036854775808))
    \tassert remi64(i64(u64(9223372036854775808)), i64(-1)).ok == false
    }
    """

    File.write!(
      Path.join(dir, "wordops_test.v"),
      "module wordops\n" <> Enum.join(body ++ [anchors], "\n\n") <> "\n"
    )

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(dir, ["-cc", "gcc", "-prod", "-check-overflow", "test", "."])
  end

  defp word_shapes do
    binary = for {op, _} <- @plain ++ @opts ++ @cmps, do: {op, :bin}
    binary ++ [{:not, :un}, {:shl, :shift}, {:shr, :shift}]
  end

  defp word_defs(tn) do
    l = String.downcase(tn)
    sig2 = "Π (a : #{tn}) → Π (b : #{tn}) →"
    lam2 = "λ (a : #{tn}) → λ (b : #{tn}) →"

    plain =
      for {op, kw} <- @plain, do: "def #{op}#{l} : run #{sig2} #{tn} :=\n  #{lam2} #{kw} a b\n"

    opts =
      for {op, kw} <- @opts,
          do: "def #{op}#{l} : run #{sig2} Opt #{tn} :=\n  #{lam2} #{kw} a b\n"

    cmps =
      for {op, kw} <- @cmps do
        "def #{op}#{l} : run #{sig2} U64 :=\n  #{lam2}\n" <>
          "    match (#{kw} a b) motive (λ _ → U64)\n" <>
          "      | wtrue => toU64 1\n      | wfalse => toU64 0\n"
      end

    shifts =
      for {op, kw} <- [shl: "shli", shr: "shri"] do
        "def #{op}#{l} : run Π (a : #{tn}) → Π (n : Nat) → #{tn} :=\n" <>
          "  λ (a : #{tn}) → λ (n : Nat) → #{kw} a n\n"
      end

    notd = "def not#{l} : run Π (a : #{tn}) → #{tn} :=\n  λ (a : #{tn}) → noti a\n"
    Enum.join(plain ++ opts ++ cmps ++ shifts ++ [notd], "\n")
  end

  defp word_test(funs, k, w, vals, op, shape) do
    amounts = Enum.uniq([0, 1, 2, w - 1, w, w + 1, 100])

    arg_sets =
      case shape do
        :bin -> for a <- vals, b <- vals, do: [wv(k, a), wv(k, b)]
        :un -> for a <- vals, do: [wv(k, a)]
        :shift -> for a <- vals, n <- amounts, do: [wv(k, a), {:nat, n}]
      end

    name = "#{op}#{k}"

    asserts =
      Enum.map_join(arg_sets, "\n", fn args ->
        call = "#{name}(#{Enum.map_join(args, ", ", &vlit/1)})"
        expect_line(call, ev!(funs, name, args))
      end)

    "fn test_#{op}_#{k}() {\n#{asserts}\n}"
  end

  defp wv(k, n), do: {:word, k, Muro.Word.residue(k, n)}

  defp vlit({:nat, n}), do: "u64(#{n})"
  defp vlit({:word, :i64, n}), do: i64_lit(n)
  defp vlit({:word, k, n}), do: "#{k}(#{n})"

  defp i64_lit(n) do
    v = signed_i64(n)
    if v == @min_i, do: "i64(u64(9223372036854775808))", else: "i64(#{v})"
  end

  defp expect_line(call, :none), do: "\tassert #{call}.ok == false"

  defp expect_line(call, {:some, {:word, k, n}}),
    do: "\tassert #{call}.ok\n\tassert #{call}.val == #{vlit({:word, k, n})}"

  defp expect_line(call, {:word, k, n}), do: "\tassert #{call} == #{vlit({:word, k, n})}"
  defp expect_line(call, {:nat, n}), do: "\tassert #{call} == u64(#{n})"
  defp expect_line(call, other), do: flunk("no V line for #{call}: #{inspect(other)}")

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
    {out, code} = System.cmd(@v || "v", args, cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-v-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
