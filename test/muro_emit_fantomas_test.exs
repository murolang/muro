defmodule Muro.EmitFantomasTest do
  use ExUnit.Case, async: false

  @fantomas_skip (
                   path =
                     case System.get_env("MURO_FANTOMAS") do
                       env when is_binary(env) and env != "" ->
                         if(File.regular?(env), do: env, else: System.find_executable(env))

                       _ ->
                         System.find_executable("fantomas") ||
                           Path.join(System.user_home!(), ".dotnet/tools/fantomas")
                     end

                   ok? =
                     is_binary(path) and File.regular?(path) and
                       match?(
                         {_, 0},
                         System.cmd(path, ["--version"],
                           stderr_to_stdout: true,
                           env: Muro.Test.Dotnet.env()
                         )
                       )

                   if(ok?, do: false, else: "fantomas is not available")
                 )

  @box_book """
  def volume : run Π (width : U64) → Π (depth : U64) → Π (height : U64) → U64 :=
    λ (width : U64) → λ (depth : U64) → λ (height : U64) → muli (muli width depth) height

  def big-box : evidence
    {volume (toU64 1000) (toU64 2000) (toU64 3000) ≡ toU64 6000000000 : U64} := refl
  """

  @torture_book """
  def sum10 : run Π (a : U64) → Π (b : U64) → Π (c : U64) → Π (d : U64) → Π (e : U64) → Π (f : U64) → Π (g : U64) → Π (h : U64) → Π (i : U64) → Π (j : U64) → U64 :=
    λ (a : U64) → λ (b : U64) → λ (c : U64) → λ (d : U64) → λ (e : U64) → λ (f : U64) → λ (g : U64) → λ (h : U64) → λ (i : U64) → λ (j : U64) → a

  def sum10-ok : evidence
    {sum10 (toU64 1000) (toU64 2000) (toU64 3000) (toU64 4000) (toU64 5000) (toU64 6000) (toU64 7000) (toU64 8000) (toU64 9000) (toU64 10000) ≡ toU64 1000 : U64} := refl

  def neg4 : run Π (a : I64) → Π (b : I64) → Π (c : I64) → Π (d : I64) → I64 :=
    λ (a : I64) → λ (b : I64) → λ (c : I64) → λ (d : I64) → a

  def neg4-ok : evidence
    {neg4 (subi (toI64 0) (toI64 1)) (subi (toI64 0) (toI64 2)) (subi (toI64 0) (toI64 3)) (subi (toI64 0) (toI64 4)) ≡ subi (toI64 0) (toI64 1) : I64} := refl

  def id-str : run Π (s : String) → String := λ (s : String) → s
  def str50 : evidence {id-str "#{String.duplicate("a", 50)}" ≡ "#{String.duplicate("a", 50)}" : String} := refl
  def str120 : evidence {id-str "#{String.duplicate("b", 120)}" ≡ "#{String.duplicate("b", 120)}" : String} := refl

  def id-bytes : run Π (b : Bytes) → Bytes := λ (b : Bytes) → b
  def bytes13 : evidence {id-bytes b"0123456789abc" ≡ b"0123456789abc" : Bytes} := refl
  def bytes40 : evidence {id-bytes b"0123456789abcdefghijklmnopqrstuvwxyzABCD" ≡ b"0123456789abcdefghijklmnopqrstuvwxyzABCD" : Bytes} := refl

  data PairBox : Type where
    mk-pair : Nat → Nat → PairBox
    UpperPair : Nat → Nat → PairBox
    _UnderBox : Nat → PairBox
    class : Nat → PairBox

  def opt-pair : run Opt PairBox := wsome (mk-pair 1 2)
  def opt-pair-ok : evidence {opt-pair ≡ wsome (mk-pair 1 2) : Opt PairBox} := refl

  def upper-pair : run PairBox := UpperPair 1 2
  def upper-pair-ok : evidence {upper-pair ≡ UpperPair 1 2 : PairBox} := refl

  def under-box : run PairBox := _UnderBox 1
  def under-box-ok : evidence {under-box ≡ _UnderBox 1 : PairBox} := refl

  def kw-box : run PairBox := class 1
  def kw-box-ok : evidence {kw-box ≡ class 1 : PairBox} := refl

  def nested-pair : run (Bytes × Bytes) × (Bytes × Bytes) :=
    ((b"0123456789abcdef", b"0123456789abcdef"), (b"0123456789abcdef", b"0123456789abcdef"))
  def nested-pair-ok : evidence
    {nested-pair ≡ ((b"0123456789abcdef", b"0123456789abcdef"), (b"0123456789abcdef", b"0123456789abcdef")) : (Bytes × Bytes) × (Bytes × Bytes)} := refl

  def wrap-nat : run Π (n : Nat) → Nat := λ (n : Nat) → n
  def wrap-big : evidence {wrap-nat 12345678901234567890 ≡ 12345678901234567890 : Nat} := refl

  def UpperFun : run Π (a : Nat) → Π (b : Nat) → Nat :=
    λ (a : Nat) → λ (_ : Nat) → a
  def upper-fun-ok : evidence {UpperFun 1 2 ≡ 1 : Nat} := refl

  def UpperOne : run Π (a : Nat) → Nat := λ (a : Nat) → a
  def upper-one-ok : evidence {UpperOne 1 ≡ 1 : Nat} := refl

  def UpperLit : run Π (a : U8) → U8 := λ (a : U8) → a
  def upper-lit-ok : evidence {UpperLit (toU8 5) ≡ toU8 5 : U8} := refl

  def opt-none : run Opt U8 := wnone
  def opt-none-ok : evidence {opt-none ≡ wnone : Opt U8} := refl

  def unit-val : run Unit := tt
  def unit-val-ok : evidence {unit-val ≡ tt : Unit} := refl

  def atom-val : run Atom := :alpha
  def atom-val-ok : evidence {atom-val ≡ :alpha : Atom} := refl

  data Tree (A : Type) : Type where
    Leaf : A → Tree A
    Node : Tree A → Tree A → Tree A

  def take2-tree : run Π (t : Tree U64) → Π (b : Bytes) → U64 :=
    λ (_ : Tree U64) → λ (_ : Bytes) → toU64 1
  def take2-tree-ok : evidence
    {take2-tree (Node (Leaf (toU64 1)) (Node (Leaf (toU64 2)) (Leaf (toU64 3)))) b"0123456789abcdefghijklmnopqrstuvwxyzABCD" ≡ toU64 1 : U64} := refl

  ν Stream (A : Type) : Type where
    uncons : Stream A → A × Stream A

  def zeros : run Stream Nat := unfold 0 (λ (_ : Nat) → (0, 0))
  def keep : run Π (s : Stream Nat) → Stream Nat := λ (s : Stream Nat) → s
  def keep-eq : evidence {keep zeros ≡ zeros : Stream Nat} := refl
  """

  test "box.muro and skipped facts follow default Fantomas layout" do
    dir = tmp_dir()
    path = Path.join(dir, "box.muro")
    File.write!(path, @box_book)

    assert {:ok, %{source: source, tests: 1, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "box.muro", impl: "Host.Volume")

    assert source =~ "module boxTests\n\nlet MURO_BOOK = "

    assert source =~ """
           // box.muro:4 big-box
           [<global.Xunit.Fact(DisplayName = "box.muro:4 big-box")>]
           let big_box () =
               global.Xunit.Assert.Equal(6000000000UL, global.Host.Volume.volume 1000UL 2000UL 3000UL)
           """
  end

  @tag skip: @fantomas_skip
  @tag timeout: 180_000
  test "muro gen on fsharp-test targets passes fantomas --check and stays gen --check ok after fantomas" do
    dir = tmp_dir()
    File.mkdir_p!(Path.join(dir, "muro"))
    File.mkdir_p!(Path.join(dir, "tests"))
    File.write!(Path.join(dir, "muro/box.muro"), @box_book)
    File.write!(Path.join(dir, "muro/torture.muro"), @torture_book)

    File.write!(Path.join(dir, "muro/minimal.muro"), """
    def flag : run WBool := wtrue
    def flag-ok : evidence {flag ≡ wtrue : WBool} := refl
    """)

    File.write!(Path.join(dir, "muro/empty.muro"), "def idle : run Nat := 0\n")
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    backend = "fsharp-test"

    [[modules]]
    book = "muro/box.muro"
    target = "tests/BoxTests.fs"
    impl = "Host.Volume"

    [[modules]]
    book = "muro/torture.muro"
    target = "tests/TortureTests.fs"

    [[modules]]
    book = "muro/minimal.muro"
    target = "tests/MinimalTests.fs"

    [[modules]]
    book = "muro/empty.muro"
    target = "tests/EmptyTests.fs"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert {:ok, _} = Muro.Gen.generate(manifest, dir, version)
    assert :ok == Muro.Gen.check(manifest, dir, version)

    targets = [
      Path.join(dir, "tests/BoxTests.fs"),
      Path.join(dir, "tests/TortureTests.fs"),
      Path.join(dir, "tests/MinimalTests.fs"),
      Path.join(dir, "tests/EmptyTests.fs")
    ]

    before = Map.new(targets, &{&1, File.read!(&1)})

    bin = fantomas_bin!()

    {check_out, check_code} =
      System.cmd(bin, ["--check" | targets], stderr_to_stdout: true, env: Muro.Test.Dotnet.env())

    assert check_code == 0, check_out

    {fmt_out, fmt_code} =
      System.cmd(bin, targets, stderr_to_stdout: true, env: Muro.Test.Dotnet.env())

    assert fmt_code == 0, fmt_out

    for file <- targets do
      assert File.read!(file) == before[file],
             "fantomas changed #{file}:\n" <> line_diff(before[file], File.read!(file))
    end

    assert :ok == Muro.Gen.check(manifest, dir, version)
  end

  @tag skip: @fantomas_skip
  @tag timeout: 180_000
  test "fsharp-test torture cases and example books are fantomas-clean in oracle and impl modes" do
    dir = tmp_dir()
    torture_path = Path.join(dir, "torture.muro")
    File.write!(torture_path, @torture_book)

    for opts <- [
          [],
          [impl: "Host.Torture"],
          [impl: "VeryLongNamespace.SubModule.VolumeImpl"]
        ] do
      assert {:ok, %{source: source}} =
               Muro.emit_fsharp_test(torture_path, [root: dir, book: "torture.muro"] ++ opts)

      assert_fantomas_clean!(source, "torture.muro #{inspect(opts)}")
    end

    books = [
      "examples/half_ok.muro",
      "examples/even_odd.muro",
      "examples/fnv.muro",
      "examples/fnv_slice.muro",
      "examples/tree.muro",
      "examples/pair.muro",
      "examples/unboxed.muro",
      "examples/word_kind.muro",
      "examples/gpu_kernel_logic.muro",
      "examples/lower-rust/point.muro",
      "examples/lower-rust/tree.muro",
      "examples/lower-rust/lookup.muro",
      "examples/cshrl/envs/synth_bit.muro"
    ]

    for path <- books do
      {:ok, book} = Muro.Load.file(path, params: :open)
      erased = Muro.Grade.erase_book(book)

      for opts <- [[book: path], [book: path, impl: "Host.MuroImpl"]] do
        assert {:ok, %{source: src}} = Muro.Emit.FSharpTest.render(path, erased, opts)
        assert_fantomas_clean!(src, "#{path} #{inspect(opts)}")
      end
    end
  end

  defp assert_fantomas_clean!(src, label) do
    tmp = Path.join(System.tmp_dir!(), "muro_fantomas_#{System.unique_integer([:positive])}.fs")
    File.write!(tmp, src)

    try do
      bin = fantomas_bin!()

      {check_out, check_code} =
        System.cmd(bin, ["--check", tmp], stderr_to_stdout: true, env: Muro.Test.Dotnet.env())

      if check_code != 0 do
        {_fmt_out, _fmt_code} =
          System.cmd(bin, [tmp], stderr_to_stdout: true, env: Muro.Test.Dotnet.env())

        formatted = File.read!(tmp)

        flunk("fantomas changed #{label} (#{check_out}):\n" <> line_diff(src, formatted))
      end
    after
      File.rm(tmp)
    end
  end

  defp line_diff(left, right) do
    List.myers_difference(String.split(left, "\n"), String.split(right, "\n"))
    |> Enum.flat_map(fn
      {:eq, _} -> []
      {:del, xs} -> Enum.map(xs, &("- " <> &1))
      {:ins, xs} -> Enum.map(xs, &("+ " <> &1))
    end)
    |> Enum.take(40)
    |> Enum.join("\n")
  end

  defp fantomas_bin! do
    path =
      case System.get_env("MURO_FANTOMAS") do
        env when is_binary(env) and env != "" ->
          if(File.regular?(env), do: env, else: System.find_executable(env))

        _ ->
          System.find_executable("fantomas") ||
            Path.join(System.user_home!(), ".dotnet/tools/fantomas")
      end

    if is_binary(path) and File.regular?(path), do: path, else: flunk("fantomas not found")
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro-fantomas-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
