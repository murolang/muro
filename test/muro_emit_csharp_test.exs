defmodule Muro.EmitCSharpSuiteTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Emit.CSharpTest

  # The same probe as `Muro.Test.Dotnet`. The framework comes from the
  # installed SDK (`net10.0` when `dotnet --version` is 10.0), not a
  # hardcoded target. `MURO_REQUIRE_DOTNET=1` fails the suite when the
  # probe does not find an SDK. Otherwise the live tests are skipped.
  @sdk_mode Muro.Test.Dotnet.sdk_gate()
  @dotnet_skip Muro.Test.Dotnet.skip_reason(@sdk_mode, "dotnet SDK is not available")

  if @sdk_mode == :fail do
    setup_all do
      flunk(Muro.Test.Dotnet.require_failure(:sdk))
    end
  end

  @book """
  data Color : Type where
    red : Color
    box : Nat → Color
  data List (A : Type) : Type where
    nil : List A
    cons : A → List A → List A
  def round : run Π (n : Nat) → Nat :=
    λ (n : Nat) → n
  def round-ok : evidence {round (suc 0) ≡ suc 0 : Nat} := refl
  def round_ok : evidence {round (suc (suc 0)) ≡ suc (suc 0) : Nat} := refl
  def unit : run Unit := tt
  def unit-ok : evidence {unit ≡ tt : Unit} := refl
  def paint : run Color := red
  def paint-ok : evidence {paint ≡ red : Color} := refl
  def boxed : run Color := box (suc (suc 0))
  def boxed-ok : evidence {boxed ≡ box (suc (suc 0)) : Color} := refl
  def pair : run Nat × Nat := (suc 0, suc (suc 0))
  def pair-ok : evidence {pair ≡ (suc 0, suc (suc 0)) : Nat × Nat} := refl
  def bite : run U8 := toU8 5
  def bite-ok : evidence {bite ≡ toU8 5 : U8} := refl
  def neg : run I64 := subi (toI64 0) (toI64 (suc 0))
  def neg-ok : evidence {neg ≡ subi (toI64 0) (toI64 (suc 0)) : I64} := refl
  def flag : run WBool := wtrue
  def flag-ok : evidence {flag ≡ wtrue : WBool} := refl
  def hole : run Opt U8 := wnone
  def hole-ok : evidence {hole ≡ wnone : Opt U8} := refl
  def hit : run Opt U8 := wsome (toU8 5)
  def hit-ok : evidence {hit ≡ wsome (toU8 5) : Opt U8} := refl
  def say : run String := "hi"
  def say-ok : evidence {say ≡ "hi" : String} := refl
  def raw : run Bytes := b"ab"
  def raw-ok : evidence {raw ≡ b"ab" : Bytes} := refl
  def nums : run List Nat := cons (suc 0) nil
  def nums-ok : evidence {nums ≡ cons (suc 0) nil : List Nat} := refl
  ν Stream (A : Type) : Type where
    uncons : Stream A → A × Stream A
  def zeros : run Stream Nat :=
    unfold 0 (λ (_ : Nat) → (0, 0))
  def keep : run Π (s : Stream Nat) → Stream Nat :=
    λ (s : Stream Nat) → s
  def keep-eq : evidence {keep zeros ≡ zeros : Stream Nat} := refl
  def class : run Unit := tt
  def class-ok : evidence {class ≡ tt : Unit} := refl
  """

  @names ~w(
    round-ok round_ok unit-ok paint-ok boxed-ok pair-ok bite-ok neg-ok
    flag-ok hole-ok hit-ok say-ok raw-ok nums-ok keep-eq class-ok
  )

  @open_param """
  param p : run Nat
  param p-is : evidence {p ≡ 0 : Nat}
  def held : evidence {p ≡ 0 : Nat} := p-is
  """

  @idents """
  def zero : run Nat := 0
  def Equals : evidence {zero ≡ 0 : Nat} := refl
  def Equals_ : evidence {zero ≡ 0 : Nat} := refl
  def class : evidence {zero ≡ 0 : Nat} := refl
  def class_ : evidence {zero ≡ 0 : Nat} := refl
  def MURO_BOOK : evidence {zero ≡ 0 : Nat} := refl
  data Wrap : Type where
    record : Wrap
    MuroBytes : Wrap
    MuroNat : Wrap
    Values : Wrap
    MuroValues : Wrap
  def mark : run Wrap := record
  def mark-ok : evidence {mark ≡ record : Wrap} := refl
  def bare : run Wrap := MuroBytes
  def bare-ok : evidence {bare ≡ MuroBytes : Wrap} := refl
  def natc : run Wrap := MuroNat
  def natc-ok : evidence {natc ≡ MuroNat : Wrap} := refl
  def boxv : run Wrap := Values
  def boxv-ok : evidence {boxv ≡ Values : Wrap} := refl
  def nestv : run Wrap := MuroValues
  def nestv-ok : evidence {nestv ≡ MuroValues : Wrap} := refl
  def tag : run Atom := :red
  def tag-ok : evidence {tag ≡ :red : Atom} := refl
  """

  # Elixir eats `\x` and `\"` in a heredoc. The book muro checks is the
  # text after those escapes, so the backslash is written twice here.
  @shapes """
  data Color : Type where
    red : Color
  def wide32 : run U32 := toU32 5
  def wide32-ok : evidence {wide32 ≡ toU32 5 : U32} := refl
  def wide64 : run U64 := toU64 5
  def wide64-ok : evidence {wide64 ≡ toU64 5 : U64} := refl
  def huge : run Nat := 18446744073709551616
  def huge-ok : evidence {huge ≡ 18446744073709551616 : Nat} := refl
  def bot : run I64 := toI64 9223372036854775808
  def bot-ok : evidence {bot ≡ toI64 9223372036854775808 : I64} := refl
  def quoted : run String := "a\\"b"
  def quoted-ok : evidence {quoted ≡ "a\\"b" : String} := refl
  def raw : run Bytes := b"\\xFF"
  def raw-ok : evidence {raw ≡ b"\\xFF" : Bytes} := refl
  def nest : run Nat × Color := (suc 0, red)
  def nest-ok : evidence {nest ≡ (suc 0, red) : Nat × Color} := refl
  """

  test "a hyphen folds, an object method gains a trailing underscore, and a keyword gains @" do
    assert CSharpTest.ident("round-ok") == "round_ok"
    assert CSharpTest.ident("class") == "@class"
    assert CSharpTest.ident("class_") == "class_"
    assert CSharpTest.ident("Equals") == "Equals_"
    assert CSharpTest.ident("ReferenceEquals") == "ReferenceEquals_"
    assert CSharpTest.ident("record") == "@record"
    assert CSharpTest.ident("field") == "@field"
    assert CSharpTest.ident("extension") == "@extension"
    assert CSharpTest.ident("allows") == "@allows"
    assert CSharpTest.ident("2nd") == "muro_2nd"
    assert CSharpTest.ident("GetHashCode") == "GetHashCode_"
    assert CSharpTest.ident("red") == "red"
    assert CSharpTest.type_ident("Equals") == "Equals_"
    assert CSharpTest.type_ident("ReferenceEquals") == "ReferenceEquals_"
    assert CSharpTest.type_ident("GetHashCode") == "GetHashCode_"
    assert CSharpTest.type_ident("GetType") == "GetType_"
    assert CSharpTest.type_ident("ToString") == "ToString_"
    assert CSharpTest.type_ident("Finalize") == "Finalize_"
    assert CSharpTest.type_ident("MemberwiseClone") == "MemberwiseClone_"
    assert CSharpTest.type_ident("PrintMembers") == "PrintMembers_"
    assert CSharpTest.type_ident("Deconstruct") == "Deconstruct_"
    assert CSharpTest.type_ident("record") == "@record"
    assert CSharpTest.type_ident("field") == "@field"
    assert CSharpTest.type_ident("extension") == "@extension"
    assert CSharpTest.type_ident("allows") == "@allows"
    assert CSharpTest.type_ident("class") == "@class"
    assert CSharpTest.type_ident("red") == "red_"
    assert CSharpTest.class_name("rounding.muro") == "roundingTests"
    assert CSharpTest.class_name("/tmp/word-kind.muro") == "word_kindTests"
    assert CSharpTest.class_name("class.muro") == "classTests"
    assert CSharpTest.class_name("2nd.muro") == "muro_2ndTests"
    assert CSharpTest.impl_type("rounding.muro") == "rounding"
    assert CSharpTest.impl_type("class.muro") == "@class"
    assert CSharpTest.impl_type("2nd.muro") == "muro_2nd"
    assert CSharpTest.type_name?("Host.Rounding")
    assert CSharpTest.type_name?("global::Host.Rounding")
    assert CSharpTest.type_name?("global::Math")
    assert CSharpTest.type_name?("global::@class")
    assert CSharpTest.type_name?("global::Host.@class")
    assert CSharpTest.type_name?("@class")
    assert CSharpTest.type_name?("@int")
    refute CSharpTest.type_name?("class")
    refute CSharpTest.type_name?("int")
    refute CSharpTest.type_name?("1bad")
    refute CSharpTest.type_name?(".Rounding")
    refute CSharpTest.type_name?("Rounding.")
    refute CSharpTest.type_name?("global::")
    refute CSharpTest.type_name?("global::.Rounding")
    refute CSharpTest.type_name?("global::Rounding.")
    refute CSharpTest.type_name?("global::class")
    refute CSharpTest.type_name?("global::global::Host.Rounding")
    refute CSharpTest.type_name?("Host.global::Rounding")
    refute CSharpTest.type_name?("global.Rounding")
    refute CSharpTest.type_name?("")
  end

  test "print_value renders the host literals" do
    assert CSharpTest.print_value(:ze, []) == {:ok, "MuroValues.MuroNat(\"0\")"}
    assert CSharpTest.print_value({:nat, 2}, []) == {:ok, "MuroValues.MuroNat(\"2\")"}

    assert CSharpTest.print_value({:nat, 18_446_744_073_709_551_616}, []) ==
             {:ok, "MuroValues.MuroNat(\"18446744073709551616\")"}

    assert CSharpTest.print_value(:one, []) == {:ok, "new MuroValues.Unit()"}

    assert CSharpTest.print_value({:pair, {:nat, 1}, {:nat, 2}}, []) ==
             {:ok, "(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\"))"}

    assert CSharpTest.print_value({:word, {:lit, :u8, 5}, []}, []) == {:ok, "(byte)5"}
    assert CSharpTest.print_value({:word, {:lit, :u8, 255}, []}, []) == {:ok, "(byte)255"}
    assert CSharpTest.print_value({:word, {:lit, :u32, 5}, []}, []) == {:ok, "5u"}

    assert CSharpTest.print_value({:word, {:lit, :u64, 18_446_744_073_709_551_615}, []}, []) ==
             {:ok, "18446744073709551615UL"}

    assert CSharpTest.print_value({:word, {:lit, :i64, 18_446_744_073_709_551_615}, []}, []) ==
             {:ok, "-1L"}

    assert CSharpTest.print_value({:word, {:lit, :i64, 9_223_372_036_854_775_808}, []}, []) ==
             {:ok, "long.MinValue"}

    assert CSharpTest.print_value({:word, true, []}, []) == {:ok, "true"}
    assert CSharpTest.print_value({:word, false, []}, []) == {:ok, "false"}

    assert CSharpTest.print_value({:word, :none, []}, []) == {:ok, "new MuroValues.MuroNone()"}

    assert CSharpTest.print_value({:word, :some, [{:word, {:lit, :u8, 5}, []}]}, []) ==
             {:ok, "new MuroValues.MuroSome<byte>((byte)5)"}

    assert CSharpTest.print_value({:slit, "hi"}, []) == {:ok, "\"hi\""}
    assert CSharpTest.print_value({:slit, "a\"b"}, []) == {:ok, "\"a\\\"b\""}

    assert CSharpTest.print_value({:slit, "a\u{0085}b\u{2028}c\u{2029}d"}, []) ==
             {:ok, "\"a\\u0085b\\u2028c\\u2029d\""}

    assert CSharpTest.print_value({:blit, "ab"}, []) ==
             {:ok, "new MuroValues.MuroBytes(\"6162\")"}

    assert CSharpTest.print_value({:blit, <<255>>}, []) ==
             {:ok, "new MuroValues.MuroBytes(\"ff\")"}

    assert CSharpTest.print_value({:atom, "red"}, []) ==
             {:ok, "new MuroValues.MuroAtom(\"red\")"}

    assert CSharpTest.print_value({:lam, :affine, :nat, "n", :ze}, []) == {:error, :function}
    assert CSharpTest.print_value({:unf, :ze, :ze}, []) == {:error, :stream}
    assert CSharpTest.print_value({:addi, :ze, :ze}, []) == {:error, :machine}
  end

  test "a book with n closed equations emits n facts, and words are literals" do
    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: source, skips: skips, tests: tests}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro")

    assert tests + length(skips) == length(@names)
    assert length(skips) == 1
    assert hd(skips).name == "keep-eq"
    assert hd(skips).reason =~ "stream"
    assert tests == 15

    assert fact_names(source) == [
             "round_ok",
             "round_ok_2",
             "unit_ok",
             "paint_ok",
             "boxed_ok",
             "pair_ok",
             "bite_ok",
             "neg_ok",
             "flag_ok",
             "hole_ok",
             "hit_ok",
             "say_ok",
             "raw_ok",
             "nums_ok",
             "keep_eq",
             "class_ok"
           ]

    assert String.starts_with?(source, "// <auto-generated/>\n#pragma warning disable 1591\n")
    assert source =~ "public class roundingTests"
    refute source =~ "using System.Globalization;"
    refute source =~ "using System.Numerics;"
    refute source =~ "using Xunit"
    refute source =~ "byte[]"
    refute source =~ "MuroAtom"

    assert source =~ "public readonly record struct Unit;"
    assert source =~ "public readonly record struct MuroBytes(string Hex);"
    assert source =~ "public interface IMuroOpt { }"
    assert source =~ "public readonly record struct MuroNone : IMuroOpt;"
    assert source =~ "public readonly record struct MuroSome<T0>(T0 F0) : IMuroOpt;"
    refute source =~ "MuroWBool"
    assert source =~ "public static global::System.Numerics.BigInteger MuroNat(string digits) =>"

    assert source =~
             "global::System.Numerics.BigInteger.Parse(digits, global::System.Globalization.NumberStyles.None, global::System.Globalization.CultureInfo.InvariantCulture);"

    assert source =~ "public interface IMuroColor { }"
    assert source =~ "public readonly record struct red_ : IMuroColor;"
    assert source =~ "public readonly record struct box_<T0>(T0 F0) : IMuroColor;"
    assert source =~ "public interface IMuroList { }"
    assert source =~ "public readonly record struct nil_ : IMuroList;"
    assert source =~ "public readonly record struct cons_<T0, T1>(T0 F0, T1 F1) : IMuroList;"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"));"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"2\"), MuroValues.MuroNat(\"2\"));"

    assert source =~ "global::Xunit.Assert.Equal(new MuroValues.Unit(), new MuroValues.Unit());"
    assert source =~ "global::Xunit.Assert.Equal(new MuroValues.red_(), new MuroValues.red_());"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.box_<global::System.Numerics.BigInteger>(MuroValues.MuroNat(\"2\")), new MuroValues.box_<global::System.Numerics.BigInteger>(MuroValues.MuroNat(\"2\")));"

    assert source =~
             "global::Xunit.Assert.Equal((MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\")), (MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\")));"

    assert source =~ "global::Xunit.Assert.Equal((byte)5, (byte)5);"
    assert source =~ "global::Xunit.Assert.Equal(-1L, -1L);"

    assert source =~ "global::Xunit.Assert.True(true);"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.MuroNone(), new MuroValues.MuroNone());"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.MuroSome<byte>((byte)5), new MuroValues.MuroSome<byte>((byte)5));"

    assert source =~ "global::Xunit.Assert.Equal(\"hi\", \"hi\");"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.MuroBytes(\"6162\"), new MuroValues.MuroBytes(\"6162\"));"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.cons_<global::System.Numerics.BigInteger, MuroValues.IMuroList>(MuroValues.MuroNat(\"1\"), new MuroValues.nil_()), new MuroValues.cons_<global::System.Numerics.BigInteger, MuroValues.IMuroList>(MuroValues.MuroNat(\"1\"), new MuroValues.nil_()));"

    refute source =~ "keep("

    keep = hd(skips)
    reason = "#{keep.name} (#{keep.file}:#{keep.line}): #{keep.reason}"
    assert source =~ "Skip = #{cs(reason)}"
    assert source =~ "public void keep_eq()"
    assert source =~ "DisplayName = "

    assert source =~
             "public const string MURO_BOOK = #{cs(Muro.Gen.book_hash(dir, "rounding.muro"))};"

    refute source =~ dir

    assert {:ok, %{source: again}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro")

    assert again == source

    {:ok, ex} = Muro.emit_exunit(path, RoundingTest, root: dir, book: "rounding.muro")
    assert ex.tests + length(ex.skips) == length(@names)
    assert "neg-ok" in Enum.map(ex.skips, & &1.name)
    refute Enum.any?(skips, &(&1.name == "neg-ok"))

    {stdout, stderr} = capture_emit([path, "--backend", "csharp-test"])
    assert stdout =~ "public class roundingTests"
    assert String.ends_with?(stdout, "\n")
    refute String.ends_with?(stdout, "\n\n")
    assert stderr =~ "#{tests} tests, #{length(skips)} skipped"
    assert stderr =~ "skipped keep-eq ("
    assert stderr =~ "): argument 1 normal form is a stream"

    {:ok, cli_stdout, _cli_stderr} = Muro.CLI.Emit.run([path, "--backend", "csharp-test"])
    assert String.ends_with?(cli_stdout, "\n")
    refute String.ends_with?(cli_stdout, "\n\n")
  end

  test "--impl names the type, and a bare keyword is refused" do
    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: source, tests: 15, skips: skips}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro", impl: "Host.Rounding")

    assert length(skips) == 1
    assert source =~ "Each fact calls Host.Rounding."

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), global::Host.Rounding.round(MuroValues.MuroNat(\"1\")));"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.Unit(), global::Host.Rounding.unit());"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.Unit(), global::Host.Rounding.@class());"

    assert source =~ "global::Xunit.Assert.True(global::Host.Rounding.flag());"

    refute source =~ "MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\")"

    assert {:ok, %{source: global_src, tests: 15, skips: [_]}} =
             Muro.emit_csharp_test(path,
               root: dir,
               book: "rounding.muro",
               impl: "global::Host.Rounding"
             )

    assert global_src =~ "Each fact calls global::Host.Rounding."
    assert global_src =~ "global::Host.Rounding.round(MuroValues.MuroNat(\"1\"))"
    refute global_src =~ "global::global::"

    assert {:ok, cli_global, _} =
             Muro.CLI.Emit.run([
               path,
               "--backend",
               "csharp-test",
               "--impl",
               "global::Host.Rounding"
             ])

    assert cli_global =~ "global::Host.Rounding.round("
    refute cli_global =~ "global::global::"

    assert {:error, "impl must be a C# type name, got: \"class\""} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro", impl: "class")

    assert {:error, "impl must be a C# type name, got: \"global::\""} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro", impl: "global::")

    assert {:raise, "", "--impl must be a C# type name, got: \"class\""} =
             Muro.CLI.Emit.run([path, "--backend", "csharp-test", "--impl", "class"])

    assert {:raise, "", "--impl must be a C# type name, got: \"global::class\""} =
             Muro.CLI.Emit.run([path, "--backend", "csharp-test", "--impl", "global::class"])

    assert {:raise, "", "--node writes the placement calls"} =
             Muro.CLI.Emit.run([path, "--backend", "csharp-test", "--node", "a"])
  end

  test "csharp-test accepts an unsupplied param and --imports" do
    {dir, path} = book("lib.muro", @open_param)

    assert {:error, refused} = Muro.emit_file(path, Lib)
    assert refused =~ "param p is supplied by a file that imports this one"

    assert {:ok, %{tests: 1, skips: [], source: source}} =
             Muro.emit_csharp_test(path, root: dir, book: "lib.muro")

    assert source =~ "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::lib.p());"
    assert source =~ "public class libTests"

    write_book(dir, "use.muro", """
    import "lib.muro"
    def q : run Nat := 0
    def q-ok : evidence {q ≡ 0 : Nat} := refl
    """)

    use = Path.join(dir, "use.muro")

    assert {:ok, %{tests: 1, skips: []}} =
             Muro.emit_csharp_test(use, root: dir, book: "use.muro")

    assert {:ok, %{tests: 2, skips: [], source: imported}} =
             Muro.emit_csharp_test(use, root: dir, book: "use.muro", imports: true)

    assert imported =~ "use.muro:"
    assert imported =~ "q-ok"
    assert imported =~ "lib.muro:"
    assert imported =~ "held"
    assert imported =~ "global::use.p()"
  end

  test "a finished object method does not collide with an evidence of that spelling" do
    {dir, path} = book("idents.muro", @idents)

    assert {:ok, %{source: source, tests: 11, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "idents.muro")

    assert fact_names(source) == [
             "Equals_",
             "Equals__2",
             "@class",
             "class_",
             "MURO_BOOK_2",
             "mark_ok",
             "bare_ok",
             "natc_ok",
             "boxv_ok",
             "nestv_ok",
             "tag_ok"
           ]

    assert source =~ "new MuroValues.@record()"
    assert source =~ "new MuroValues.MuroBytes_2()"
    assert source =~ "new MuroValues.MuroNat_2()"
    assert source =~ "new MuroValues.Values()"
    assert source =~ "new MuroValues.MuroValues_2()"
    assert source =~ "new MuroValues.MuroAtom(\"red\")"
    assert source =~ "public interface IMuroWrap { }"
    assert source =~ "public readonly record struct @record : IMuroWrap;"
    assert source =~ "public readonly record struct MuroBytes_2 : IMuroWrap;"
    assert source =~ "public readonly record struct MuroNat_2 : IMuroWrap;"
    assert source =~ "public readonly record struct Values : IMuroWrap;"
    assert source =~ "public readonly record struct MuroValues_2 : IMuroWrap;"
    refute source =~ "public void Equals()"
    refute source =~ "public void MURO_BOOK()"
    refute source =~ "public void MuroValues()"
    refute source =~ "public readonly record struct MuroBytes;"
    refute source =~ "public readonly record struct MuroValues;"

    assert {:ok, %{source: baked, tests: 11}} =
             Muro.emit_csharp_test(path, root: dir, book: "idents.muro", impl: "Host.Idents")

    assert fact_names(baked) == fact_names(source)
    assert baked =~ "global::Host.Idents.zero()"
  end

  test "words, a Nat above ulong, and a record inside a pair are literals" do
    {dir, path} = book("shapes.muro", @shapes)

    assert {:ok, %{source: source, tests: 7, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "shapes.muro")

    assert source =~ "global::Xunit.Assert.Equal(5u, 5u);"
    assert source =~ "global::Xunit.Assert.Equal(5UL, 5UL);"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"18446744073709551616\"), MuroValues.MuroNat(\"18446744073709551616\"));"

    assert source =~ "global::Xunit.Assert.Equal(long.MinValue, long.MinValue);"
    assert source =~ "global::Xunit.Assert.Equal(\"a\\\"b\", \"a\\\"b\");"

    assert source =~
             "global::Xunit.Assert.Equal(new MuroValues.MuroBytes(\"ff\"), new MuroValues.MuroBytes(\"ff\"));"

    assert source =~
             "global::Xunit.Assert.Equal((MuroValues.MuroNat(\"1\"), new MuroValues.red_()), (MuroValues.MuroNat(\"1\"), new MuroValues.red_()));"
  end

  test "a book with no equation is a class and no fact" do
    {dir, path} = book("idle.muro", "def idle : run Nat := 0\n")

    assert {:ok, %{source: source, tests: 0, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "idle.muro")

    assert source =~ "public class idleTests"
    assert source =~ "public const string MURO_BOOK = "
    refute source =~ "Xunit.Fact"
    refute source =~ "class MuroValues"
    refute source =~ "using "
  end

  @values_host """
  param p : run Nat
  param p-is : evidence {p ≡ 0 : Nat}
  def held : evidence {p ≡ 0 : Nat} := p-is
  def zero : run Nat := 0
  def zero-ok : evidence {zero ≡ 0 : Nat} := refl
  """

  test "a stem or --impl named Values is not shadowed by the helper class" do
    {dir, path} = book("Values.muro", @values_host)

    assert {:ok, %{source: source, tests: 2, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "Values.muro")

    assert source =~ "public static class MuroValues"
    refute source =~ "public static class Values"
    assert source =~ "public class ValuesTests"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::Values.p());"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"));"

    refute source =~ ", Values.p()"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "Values.muro", impl: "Values")

    assert baked =~ "Each fact calls Values."
    assert baked =~ "public static class MuroValues"

    assert baked =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::Values.p());"

    assert baked =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::Values.zero());"

    refute baked =~ ", Values.p()"
    refute baked =~ ", Values.zero()"
  end

  test "a stem or --impl named MuroValues is written global:: so it is not the helper class" do
    {dir, path} = book("MuroValues.muro", @values_host)

    assert {:ok, %{source: source, tests: 2, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "MuroValues.muro")

    assert source =~ "public static class MuroValues"
    assert source =~ "public class MuroValuesTests"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::MuroValues.p());"

    assert source =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"));"

    refute source =~ ", MuroValues.p()"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "MuroValues.muro", impl: "MuroValues")

    assert baked =~ "Each fact calls MuroValues."
    assert baked =~ "public static class MuroValues"

    assert baked =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::MuroValues.p());"

    assert baked =~
             "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global::MuroValues.zero());"

    refute baked =~ ", MuroValues.p()"
    refute baked =~ ", MuroValues.zero()"
  end

  test "mix muro.gen writes a C# file and --check sees drift" do
    dir = tmp_dir()

    write_book(dir, "priv/muro/round.muro", """
    def round : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n
    def round-ok : evidence {round (suc 0) ≡ suc 0 : Nat} := refl
    def step : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n
    def step-ok : evidence {step 0 ≡ suc 0 : Nat} := refl
    """)

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{Mix.Tasks.Muro.version()}",
      modules: [
        {"priv/muro/round.muro", "test/rounding_test.cs",
         [kind: :csharp_test, impl: "Host.Rounding"]}
      ]
    ]
    """)

    output =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run([]) end)
      end)

    assert output =~ "written test/rounding_test.cs\n"
    assert output =~ "skipped test/rounding_test.cs: step-ok (priv/muro/round.muro:"

    suite = File.read!(Path.join(dir, "test/rounding_test.cs"))
    assert {:ok, header} = Muro.Gen.parse_header(suite)
    assert header.book == "priv/muro/round.muro"
    assert header.version == Mix.Tasks.Muro.version()
    assert header.book_hash == Muro.Gen.book_hash(dir, "priv/muro/round.muro")
    assert header.body_hash == Muro.Gen.body_hash(header.body)
    assert header.body =~ "public void round_ok()"
    assert header.body =~ "Skip = "
    assert header.body =~ "global::Host.Rounding.round("

    assert String.starts_with?(
             header.body,
             "// <auto-generated/>\n#pragma warning disable 1591\n"
           )

    assert suite =~ "// Generated by Muro #{Mix.Tasks.Muro.version()}"
    refute suite =~ dir

    again =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run([]) end)
      end)

    assert again =~ "unchanged test/rounding_test.cs\n"
    assert File.read!(Path.join(dir, "test/rounding_test.cs")) == suite

    check =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end)
      end)

    assert check == "ok\n"

    File.write!(
      Path.join(dir, "test/rounding_test.cs"),
      String.replace(suite, "Rounding", "Other", global: false)
    )

    assert check_error(dir) =~ "hand-edited target"

    File.write!(Path.join(dir, "test/rounding_test.cs"), suite)

    write_book(dir, "priv/muro/round.muro", """
    def round : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n
    def round-ok : evidence {round (suc 0) ≡ suc 0 : Nat} := refl
    def step : run internal Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n
    def step-ok : evidence {step 0 ≡ suc 0 : Nat} := refl
    def extra : evidence {round 0 ≡ 0 : Nat} := refl
    """)

    assert check_error(dir) =~ "stale target"
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "dotnet build -warnaserror accepts the file and a wrong expected value fails" do
    {dir, path} = book("rounding.muro", @book)
    shapes = write_book(dir, "shapes.muro", @shapes)
    idents = write_book(dir, "idents.muro", @idents)
    values = write_book(dir, "Values.muro", @values_host)
    muro_values = write_book(dir, "MuroValues.muro", @values_host)

    assert {:ok, %{source: rounding, tests: round_n, skips: round_skips}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro")

    assert {:ok, %{source: shapes_src, tests: shapes_n, skips: []}} =
             Muro.emit_csharp_test(shapes, root: dir, book: "shapes.muro")

    assert {:ok, %{source: idents_src, tests: idents_n, skips: []}} =
             Muro.emit_csharp_test(idents, root: dir, book: "idents.muro")

    assert {:ok, %{source: values_src, tests: values_n, skips: []}} =
             Muro.emit_csharp_test(values, root: dir, book: "Values.muro")

    assert {:ok, %{source: muro_values_src, tests: muro_values_n, skips: []}} =
             Muro.emit_csharp_test(muro_values, root: dir, book: "MuroValues.muro")

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-n",
        "Probe",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out

    unit = Path.join(proj, "UnitTest1.cs")
    if File.regular?(unit), do: File.rm!(unit)

    File.write!(Path.join(proj, "Rounding.cs"), rounding)
    File.write!(Path.join(proj, "Shapes.cs"), shapes_src)
    File.write!(Path.join(proj, "Idents.cs"), idents_src)
    File.write!(Path.join(proj, "ValuesBook.cs"), values_src)
    File.write!(Path.join(proj, "MuroValuesBook.cs"), muro_values_src)

    File.write!(Path.join(proj, "ValuesHost.cs"), """
    public static class Values
    {
        public static System.Numerics.BigInteger p() =>
            System.Numerics.BigInteger.Zero;
    }
    """)

    File.write!(Path.join(proj, "MuroValuesHost.cs"), """
    public static class MuroValues
    {
        public static System.Numerics.BigInteger p() =>
            System.Numerics.BigInteger.Zero;
    }
    """)

    {build_out, build_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert build_code == 0, build_out
    assert build_out =~ "0 Warning(s)"
    assert build_out =~ "0 Error(s)"

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out

    passed = round_n + shapes_n + idents_n + values_n + muro_values_n
    skipped = length(round_skips)

    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+#{passed},\s+Skipped:\s+#{skipped}/

    broken =
      String.replace(
        rounding,
        "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"));",
        "global::Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"1\"));",
        global: false
      )

    assert broken != rounding
    File.write!(Path.join(proj, "Rounding.cs"), broken)

    {_rebuild, rebuild_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert rebuild_code == 0

    {fail_out, fail_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert fail_code != 0
    assert fail_out =~ "Failed!"
  end

  test "unused MuroValues helpers are omitted in oracle mode and after skips" do
    {dir, oracle_path} =
      book("unused_oracle.muro", """
      data Color : Type where
        red : Color
      def f : run Π (c : Color) → Nat := λ (c : Color) → 0
      def f-ok : evidence {f red ≡ 0 : Nat} := refl
      """)

    assert {:ok, %{source: oracle_src, tests: 1, skips: []}} =
             Muro.emit_csharp_test(oracle_path, root: dir, book: "unused_oracle.muro")

    assert oracle_src =~ "MuroNat"
    refute oracle_src =~ "red_"

    skip_path =
      write_book(dir, "unused_skip.muro", """
      ν Stream (A : Type) : Type where
        uncons : Stream A → A × Stream A
      def zeros : run Stream Nat := unfold 0 (λ (_ : Nat) → (0, 0))
      def take-pair : run Π (n : Nat) → Π (s : Stream Nat) → Stream Nat :=
        λ (_ : Nat) → λ (s : Stream Nat) → s
      def only-eq : evidence {take-pair 1 zeros ≡ zeros : Stream Nat} := refl
      """)

    assert {:ok, %{source: skip_src, tests: 0, skips: [_]}} =
             Muro.emit_csharp_test(skip_path, root: dir, book: "unused_skip.muro")

    refute skip_src =~ "class MuroValues"
    refute skip_src =~ "MuroNat"
  end

  test "DisplayName stays clean under symlinks and sibling working directories" do
    dir = tmp_dir()
    sub = Path.join(dir, "Proofs/Sub")
    sibling = Path.join(dir, "OtherCwd")
    File.mkdir_p!(sub)
    File.mkdir_p!(sibling)

    book_path =
      write_book(dir, "Proofs/Sub/Order.muro", """
      def z : run Nat := 0
      def z-ok : evidence {z ≡ 0 : Nat} := refl
      """)

    link = Path.join(dir, "sym_root")
    File.ln_s!(dir, link)
    via_link = Path.join(link, "Proofs/Sub/Order.muro")

    in_dir(dir, fn ->
      assert {:ok, %{source: src, tests: 1}} = Muro.emit_csharp_test(via_link)
      assert src =~ ~s|DisplayName = "Proofs/Sub/Order.muro:2 z-ok"|
      refute src =~ ".."
    end)

    in_dir(sibling, fn ->
      assert {:ok, %{source: src, tests: 1}} = Muro.emit_csharp_test(book_path)
      assert src =~ ~s|DisplayName = "Order.muro:2 z-ok"|
      refute src =~ ".."
    end)
  end

  test "param equations with machine word types emit runnable facts" do
    {dir, path} =
      book("pwords.muro", """
      param f-u8 : run Π (x : U8) → U8
      param f-u8-ok : evidence {f-u8 (toU8 5) ≡ toU8 5 : U8}
      def ok-u8 : evidence {f-u8 (toU8 5) ≡ toU8 5 : U8} := f-u8-ok

      param f-u32 : run Π (x : U32) → U32
      param f-u32-ok : evidence {f-u32 (toU32 7) ≡ toU32 7 : U32}
      def ok-u32 : evidence {f-u32 (toU32 7) ≡ toU32 7 : U32} := f-u32-ok

      param f-u64 : run Π (x : U64) → U64
      param f-u64-ok : evidence {f-u64 (toU64 9) ≡ toU64 9 : U64}
      def ok-u64 : evidence {f-u64 (toU64 9) ≡ toU64 9 : U64} := f-u64-ok

      param f-i64 : run Π (x : I64) → I64
      param f-i64-ok : evidence {f-i64 (subi (toI64 0) (toI64 1)) ≡ subi (toI64 0) (toI64 1) : I64}
      def ok-i64 : evidence {f-i64 (subi (toI64 0) (toI64 1)) ≡ subi (toI64 0) (toI64 1) : I64} := f-i64-ok

      param f-wb : run Π (x : WBool) → WBool
      param f-wb-ok : evidence {f-wb wtrue ≡ wtrue : WBool}
      def ok-wb : evidence {f-wb wtrue ≡ wtrue : WBool} := f-wb-ok

      param f-opt : run Π (x : Opt U8) → Opt U8
      param f-opt-ok : evidence {f-opt (wsome (toU8 3)) ≡ wsome (toU8 3) : Opt U8}
      def ok-opt : evidence {f-opt (wsome (toU8 3)) ≡ wsome (toU8 3) : Opt U8} := f-opt-ok

      param p64 : run U64
      param p64-ok : evidence {p64 ≡ toU64 42 : U64}
      def ok-p64 : evidence {p64 ≡ toU64 42 : U64} := p64-ok
      """)

    assert {:ok, %{source: source, tests: 7, skips: []}} =
             Muro.emit_csharp_test(path, root: dir, book: "pwords.muro", impl: "WordHost")

    assert source =~ "global::WordHost.f_u8((byte)5)"
    assert source =~ "global::WordHost.f_u32(7u)"
    assert source =~ "global::WordHost.f_u64(9UL)"
    assert source =~ "global::WordHost.f_i64(-1L)"
    assert source =~ "global::WordHost.f_wb(true)"
    assert source =~ "global::Xunit.Assert.True(global::WordHost.f_wb(true));"
    assert source =~ "global::WordHost.f_opt(new MuroValues.MuroSome<byte>((byte)3))"
    assert source =~ "global::WordHost.p64()"
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "unicode line terminators and all identifier collision classes build cleanly with dotnet" do
    dir = tmp_dir()

    unicode_path =
      write_book(dir, "unicode_ls.muro", """
      def s1 : run String := "a\\u{0085}b"
      def s1-ok : evidence {s1 ≡ "a\\u{0085}b" : String} := refl
      def s2 : run String := "a\\u{2028}b"
      def s2-ok : evidence {s2 ≡ "a\\u{2028}b" : String} := refl
      def s3 : run String := "a\\u{2029}b"
      def s3-ok : evidence {s3 ≡ "a\\u{2029}b" : String} := refl
      """)

    ctor_members_path =
      write_book(dir, "ctor_members.muro", """
      data RecMembers : Type where
        Equals : RecMembers
        ReferenceEquals : RecMembers
        GetHashCode : RecMembers
        GetType : RecMembers
        ToString : RecMembers
        Finalize : RecMembers
        MemberwiseClone : RecMembers
        PrintMembers : RecMembers
        Deconstruct : Nat → RecMembers
        T0 : Nat → Nat → RecMembers
        T1 : Nat → Nat → RecMembers
        F0 : Nat → Nat → RecMembers
        F1 : Nat → Nat → RecMembers
        BigInteger : RecMembers
        NumberStyles : RecMembers
        CultureInfo : RecMembers

      def m1 : run RecMembers := Equals
      def m1-ok : evidence {m1 ≡ Equals : RecMembers} := refl
      def m2 : run RecMembers := ReferenceEquals
      def m2-ok : evidence {m2 ≡ ReferenceEquals : RecMembers} := refl
      def m3 : run RecMembers := GetHashCode
      def m3-ok : evidence {m3 ≡ GetHashCode : RecMembers} := refl
      def m4 : run RecMembers := GetType
      def m4-ok : evidence {m4 ≡ GetType : RecMembers} := refl
      def m5 : run RecMembers := ToString
      def m5-ok : evidence {m5 ≡ ToString : RecMembers} := refl
      def m6 : run RecMembers := Finalize
      def m6-ok : evidence {m6 ≡ Finalize : RecMembers} := refl
      def m7 : run RecMembers := MemberwiseClone
      def m7-ok : evidence {m7 ≡ MemberwiseClone : RecMembers} := refl
      def m8 : run RecMembers := PrintMembers
      def m8-ok : evidence {m8 ≡ PrintMembers : RecMembers} := refl
      def m9 : run RecMembers := Deconstruct 1
      def m9-ok : evidence {m9 ≡ Deconstruct 1 : RecMembers} := refl
      def m10 : run RecMembers := T0 1 2
      def m10-ok : evidence {m10 ≡ T0 1 2 : RecMembers} := refl
      def m11 : run RecMembers := T1 1 2
      def m11-ok : evidence {m11 ≡ T1 1 2 : RecMembers} := refl
      def m12 : run RecMembers := F0 1 2
      def m12-ok : evidence {m12 ≡ F0 1 2 : RecMembers} := refl
      def m13 : run RecMembers := F1 1 2
      def m13-ok : evidence {m13 ≡ F1 1 2 : RecMembers} := refl
      def m14 : run RecMembers := BigInteger
      def m14-ok : evidence {m14 ≡ BigInteger : RecMembers} := refl
      def m15 : run RecMembers := NumberStyles
      def m15-ok : evidence {m15 ≡ NumberStyles : RecMembers} := refl
      def m16 : run RecMembers := CultureInfo
      def m16-ok : evidence {m16 ≡ CultureInfo : RecMembers} := refl
      """)

    sameclass_path =
      write_book(dir, "sameclass.muro", """
      def zero : run Nat := 0
      def sameclassTests : evidence {zero ≡ 0 : Nat} := refl
      def ReferenceEquals : evidence {zero ≡ 0 : Nat} := refl
      def ReferenceEquals_ : evidence {zero ≡ 0 : Nat} := refl
      def BigInteger : evidence {zero ≡ 0 : Nat} := refl
      def NumberStyles : evidence {zero ≡ 0 : Nat} := refl
      def CultureInfo : evidence {zero ≡ 0 : Nat} := refl
      def Xunit : evidence {zero ≡ 0 : Nat} := refl
      def Host : evidence {zero ≡ 0 : Nat} := refl
      """)

    assert {:ok, %{source: unicode_src, tests: 3, skips: []}} =
             Muro.emit_csharp_test(unicode_path, root: dir, book: "unicode_ls.muro")

    assert unicode_src =~ ~s|"a\\u0085b"|
    assert unicode_src =~ ~s|"a\\u2028b"|
    assert unicode_src =~ ~s|"a\\u2029b"|

    assert {:ok, %{source: ctor_src, tests: 16, skips: []}} =
             Muro.emit_csharp_test(ctor_members_path, root: dir, book: "ctor_members.muro")

    assert ctor_src =~ "public interface IMuroRecMembers { }"
    assert ctor_src =~ "public readonly record struct Equals_ : IMuroRecMembers;"
    assert ctor_src =~ "public readonly record struct Deconstruct_<T0>(T0 F0) : IMuroRecMembers;"

    assert ctor_src =~
             "public readonly record struct T0<MT0, MT1>(MT0 F0, MT1 F1) : IMuroRecMembers;"

    assert ctor_src =~
             "public readonly record struct F0<T0, T1>(T0 MF0, T1 MF1) : IMuroRecMembers;"

    assert {:ok, %{source: same_src, tests: 8, skips: []}} =
             Muro.emit_csharp_test(sameclass_path,
               root: dir,
               book: "sameclass.muro",
               impl: "Host.Impl"
             )

    assert same_src =~ "public void sameclassTests_2()"
    assert same_src =~ "public void ReferenceEquals_()"
    assert same_src =~ "public void ReferenceEquals__2()"
    assert same_src =~ "global::Host.Impl.zero()"

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-n",
        "Collisions",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    unit = Path.join(proj, "UnitTest1.cs")
    if File.regular?(unit), do: File.rm!(unit)

    File.write!(Path.join(proj, "UnicodeLs.cs"), unicode_src)
    File.write!(Path.join(proj, "CtorMembers.cs"), ctor_src)
    File.write!(Path.join(proj, "SameClass.cs"), same_src)

    File.write!(Path.join(proj, "HostImpl.cs"), """
    namespace Host
    {
        public static class Impl
        {
            public static global::System.Numerics.BigInteger zero() =>
                global::System.Numerics.BigInteger.Zero;
        }
    }
    """)

    {build_out, build_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert build_code == 0, build_out
    assert build_out =~ "0 Warning(s)"
    assert build_out =~ "0 Error(s)"

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+27,\s+Skipped:\s+0/
  end

  test "csharp-test --namespace wraps class in file-scoped namespace, validates names, and keeps default unchanged" do
    assert CSharpTest.namespace_name?("Acme")
    assert CSharpTest.namespace_name?("Acme.Billing")
    assert CSharpTest.namespace_name?("Acme.@class")
    assert CSharpTest.namespace_name?("@namespace.Tests")
    refute CSharpTest.namespace_name?("")
    refute CSharpTest.namespace_name?("class")
    refute CSharpTest.namespace_name?("namespace")
    refute CSharpTest.namespace_name?("global")
    refute CSharpTest.namespace_name?("global::Acme")
    refute CSharpTest.namespace_name?("1bad")
    refute CSharpTest.namespace_name?(".Acme")
    refute CSharpTest.namespace_name?("Acme.")
    refute CSharpTest.namespace_name?("Acme..Billing")
    refute CSharpTest.namespace_name?("Acme-Billing")
    refute CSharpTest.namespace_name?(nil)
    refute CSharpTest.namespace_name?(:Acme)

    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: default_src}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro")

    assert {:ok, %{source: nil_src}} =
             Muro.emit_csharp_test(path, root: dir, book: "rounding.muro", namespace: nil)

    assert default_src == nil_src
    refute default_src =~ ~r/^namespace /m

    assert {:ok, %{source: ns_src, tests: 15, skips: [_]}} =
             Muro.emit_csharp_test(path,
               root: dir,
               book: "rounding.muro",
               namespace: "Acme.Billing"
             )

    assert [
             "// <auto-generated/>",
             "#pragma warning disable 1591",
             "// Closed equations of rounding.muro as C# tests.",
             "// Each fact compares the two normal forms. A call names rounding.",
             "// A skipped fact records an equation this encoding does not write.",
             "",
             "namespace Acme.Billing;",
             "",
             "public class roundingTests" | _
           ] = String.split(ns_src, "\n")

    assert {:ok, cli_out, cli_err} =
             Muro.CLI.Emit.run([
               path,
               "--backend",
               "csharp-test",
               "--namespace",
               "Acme.Billing"
             ])

    assert cli_out =~ "\n\nnamespace Acme.Billing;\n\npublic class roundingTests\n"
    refute String.ends_with?(cli_out, "\n\n")
    assert cli_err =~ "15 tests, 1 skipped\n"

    for bad <- ["", "class", "1bad", "Acme."] do
      assert {:error, msg} =
               Muro.emit_csharp_test(path, root: dir, book: "rounding.muro", namespace: bad)

      assert msg =~ "namespace must be a C# namespace name"

      assert {:raise, "", cli_msg} =
               Muro.CLI.Emit.run([path, "--backend", "csharp-test", "--namespace", bad])

      assert cli_msg =~ "--namespace must be a C# namespace name"
    end

    assert {:raise, "", wrong_backend} =
             Muro.CLI.Emit.run([path, "--backend", "rust-test", "--namespace", "Acme.Billing"])

    assert wrong_backend ==
             "--namespace is only valid with --backend lean, --backend csharp-test, or --backend fsharp-test"
  end

  test "muro gen and muro gen --check honor namespace in muro.toml and muro.exs for csharp-test" do
    dir = tmp_dir()
    version = Mix.Tasks.Muro.version()

    book_src = """
    def one : run Nat := suc 0
    def one-ok : evidence {one ≡ suc 0 : Nat} := refl
    """

    write_book(dir, "muro/a/list.muro", book_src)
    write_book(dir, "muro/b/list.muro", book_src)

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    backend = "csharp-test"

    [[modules]]
    book = "muro/a/list.muro"
    target = "tests/CoreListTests.cs"
    namespace = "Acme.Core"

    [[modules]]
    book = "muro/b/list.muro"
    target = "tests/ImagesListTests.cs"
    namespace = "Acme.Images"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert {:ok, lines} = Muro.Gen.generate(manifest, dir, version)
    assert "written tests/CoreListTests.cs" in lines
    assert "written tests/ImagesListTests.cs" in lines
    assert :ok == Muro.Gen.check(manifest, dir, version)

    core = File.read!(Path.join(dir, "tests/CoreListTests.cs"))
    images = File.read!(Path.join(dir, "tests/ImagesListTests.cs"))
    assert {:ok, core_hdr} = Muro.Gen.parse_header(core)
    assert {:ok, img_hdr} = Muro.Gen.parse_header(images)

    assert String.starts_with?(
             core_hdr.body,
             "// <auto-generated/>\n#pragma warning disable 1591\n"
           )

    assert core_hdr.body =~ "\n\nnamespace Acme.Core;\n\npublic class listTests\n"
    assert img_hdr.body =~ "\n\nnamespace Acme.Images;\n\npublic class listTests\n"

    # Changing the namespace in the manifest makes --check report drift.
    File.write!(
      Path.join(dir, "muro.toml"),
      File.read!(Path.join(dir, "muro.toml")) |> String.replace("Acme.Images", "Acme.Media")
    )

    assert {:ok, updated} = Muro.Manifest.load(dir)
    assert {:error, drift} = Muro.Gen.check(updated, dir, version)
    assert drift =~ "tests/ImagesListTests.cs: differs from what muro/b/list.muro emits"

    assert {:ok, _} = Muro.Gen.generate(updated, dir, version)
    assert :ok == Muro.Gen.check(updated, dir, version)

    # Hand-editing the namespace line in the target is caught as a hand edit.
    File.write!(
      Path.join(dir, "tests/CoreListTests.cs"),
      String.replace(core, "namespace Acme.Core;", "namespace Acme.HandEdited;")
    )

    assert {:error, edited} = Muro.Gen.check(updated, dir, version)
    assert edited =~ "tests/CoreListTests.cs: hand-edited target"

    # Also verify muro.exs manifest entries with namespace:.
    exs_dir = tmp_dir()
    write_book(exs_dir, "priv/muro/list.muro", book_src)

    File.write!(Path.join(exs_dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
        {"priv/muro/list.muro", "test/ListTests.cs",
         [kind: :csharp_test, namespace: "Acme.Exs"]}
      ]
    ]
    """)

    assert {:ok, exs_manifest} = Muro.Manifest.load(exs_dir)

    assert {:ok, ["written test/ListTests.cs"]} =
             Muro.Gen.generate(exs_manifest, exs_dir, version)

    assert :ok == Muro.Gen.check(exs_manifest, exs_dir, version)
    assert File.read!(Path.join(exs_dir, "test/ListTests.cs")) =~ "namespace Acme.Exs;\n"
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "same-stem C# books with distinct --namespace values build and pass in one xUnit project" do
    dir = tmp_dir()

    assert {:ok, %{source: list_core, tests: t1}} =
             Muro.emit_csharp_test("examples/list.muro", namespace: "Acme.Core")

    assert {:ok, %{source: list_cshrl, tests: t2}} =
             Muro.emit_csharp_test("examples/cshrl/std/list.muro", namespace: "Acme.Cshrl")

    assert {:ok, %{source: tree_core, tests: t3}} =
             Muro.emit_csharp_test("examples/tree.muro", namespace: "Acme.Core")

    assert {:ok, %{source: tree_rust, tests: t4}} =
             Muro.emit_csharp_test("examples/lower-rust/tree.muro", namespace: "Acme.@class")

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-n",
        "SameStemNs",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    unit = Path.join(proj, "UnitTest1.cs")
    if File.regular?(unit), do: File.rm!(unit)

    File.write!(Path.join(proj, "CoreListTests.cs"), list_core)
    File.write!(Path.join(proj, "CshrlListTests.cs"), list_cshrl)
    File.write!(Path.join(proj, "CoreTreeTests.cs"), tree_core)
    File.write!(Path.join(proj, "LowerRustTreeTests.cs"), tree_rust)

    {build_out, build_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert build_code == 0, build_out
    assert build_out =~ "0 Warning(s)"
    assert build_out =~ "0 Error(s)"

    total = t1 + t2 + t3 + t4
    assert total > 0

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+#{total},/
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "--impl interops with C# bool, marker interfaces for ADTs and Opt, recursive ADTs, and global:: prefix" do
    dir = tmp_dir()

    interop_path =
      write_book(dir, "pricing.muro", """
      data Color : Type where
        red : Color
        box : Nat → Color

      data Point : Type where
        mk : U64 → U64 → Point

      data List (A : Type) : Type where
        nil : List A
        cons : A → List A → List A

      data Tree (A : Type) : Type where
        leaf : A → Tree A
        node : Tree A → Tree A → Tree A

      data Choice : Type where
        IMuroOpt : Choice
        other : Choice

      def is-zero : run Π (n : U64) → WBool := λ (n : U64) → eqi n (toU64 0)
      def neg-bool : run Π (b : WBool) → WBool :=
        λ (b : WBool) → match b motive (λ _ → WBool) | wtrue => wfalse | wfalse => wtrue
      def color-of : run Π (b : WBool) → Color :=
        λ (b : WBool) → match b motive (λ _ → Color) | wtrue => red | wfalse => box (suc (suc 0))
      def point-of : run Π (x : U64) → Π (y : U64) → Point :=
        λ (x : U64) → λ (y : U64) → mk x y
      def list-of : run Π (n : U64) → List Nat :=
        λ (_ : U64) → cons (suc 0) (cons (suc (suc 0)) nil)
      def empty-list : run List Nat := nil
      def tree-of : run Tree U64 := node (leaf (toU64 1)) (node (leaf (toU64 2)) (leaf (toU64 3)))
      def opt-none : run Opt U8 := wnone
      def opt-some : run Π (x : U8) → Opt U8 := λ (x : U8) → wsome x
      def opt-nested-none : run Opt (Opt U8) := wsome wnone
      def opt-nested-some : run Opt (Opt U8) := wsome (wsome (toU8 5))
      def pair-ifaces : run List Nat × Color := (nil, red)
      def user-choice : run Choice := IMuroOpt

      param p-bool : run WBool
      param q-bool : run WBool
      param pq-bool : evidence {p-bool ≡ q-bool : WBool}

      def is-zero-t : evidence {is-zero (toU64 0) ≡ wtrue : WBool} := refl
      def is-zero-f : evidence {is-zero (toU64 5) ≡ wfalse : WBool} := refl
      def neg-t : evidence {neg-bool wfalse ≡ wtrue : WBool} := refl
      def neg-f : evidence {neg-bool wtrue ≡ wfalse : WBool} := refl
      def pq-ok : evidence {p-bool ≡ q-bool : WBool} := pq-bool
      def color-red : evidence {color-of wtrue ≡ red : Color} := refl
      def color-box : evidence {color-of wfalse ≡ box (suc (suc 0)) : Color} := refl
      def point-ok : evidence {point-of (toU64 3) (toU64 4) ≡ mk (toU64 3) (toU64 4) : Point} := refl
      def list-ok : evidence {list-of (toU64 2) ≡ cons (suc 0) (cons (suc (suc 0)) nil) : List Nat} := refl
      def empty-list-ok : evidence {empty-list ≡ nil : List Nat} := refl
      def tree-ok : evidence {tree-of ≡ node (leaf (toU64 1)) (node (leaf (toU64 2)) (leaf (toU64 3))) : Tree U64} := refl
      def opt-none-ok : evidence {opt-none ≡ wnone : Opt U8} := refl
      def opt-some-ok : evidence {opt-some (toU8 5) ≡ wsome (toU8 5) : Opt U8} := refl
      def opt-nested-none-ok : evidence {opt-nested-none ≡ wsome wnone : Opt (Opt U8)} := refl
      def opt-nested-some-ok : evidence {opt-nested-some ≡ wsome (wsome (toU8 5)) : Opt (Opt U8)} := refl
      def pair-ifaces-ok : evidence {pair-ifaces ≡ (nil, red) : List Nat × Color} := refl
      def user-choice-ok : evidence {user-choice ≡ IMuroOpt : Choice} := refl
      """)

    assert {:ok, %{source: cs_src, tests: 17, skips: []}} =
             Muro.emit_csharp_test(interop_path,
               root: dir,
               book: "pricing.muro",
               impl: "global::MyApp.PricingHost"
             )

    refute cs_src =~ "MuroWBool"
    refute cs_src =~ "global::global::"
    assert cs_src =~ "global::Xunit.Assert.True(global::MyApp.PricingHost.is_zero(0UL));"
    assert cs_src =~ "global::Xunit.Assert.False(global::MyApp.PricingHost.is_zero(5UL));"

    assert cs_src =~
             "global::Xunit.Assert.Equal(global::MyApp.PricingHost.q_bool(), global::MyApp.PricingHost.p_bool());"

    assert cs_src =~ "public interface IMuroOpt { }"
    assert cs_src =~ "public interface IMuroChoice { }"
    assert cs_src =~ "public readonly record struct IMuroOpt_2 : IMuroChoice;"
    assert cs_src =~ "public interface IMuroColor { }"
    assert cs_src =~ "public interface IMuroList { }"
    assert cs_src =~ "public interface IMuroTree { }"
    refute cs_src =~ "IMuroPoint"
    assert cs_src =~ "public readonly record struct mk_<T0, T1>(T0 F0, T1 F1);"
    assert cs_src =~ "new MuroValues.MuroSome<MuroValues.IMuroOpt>(new MuroValues.MuroNone())"

    # Also verify manifest loading accepts global:: in muro.toml.
    version = Mix.Tasks.Muro.version()
    muro_dir = Path.join(dir, "manifest_probe")
    File.mkdir_p!(muro_dir)
    File.write!(Path.join(muro_dir, "pricing.muro"), File.read!(interop_path))

    File.write!(Path.join(muro_dir, "muro.toml"), """
    muro = "#{version}"
    backend = "csharp-test"

    [[modules]]
    book = "pricing.muro"
    target = "PricingTests.cs"
    impl = "global::MyApp.PricingHost"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(muro_dir)
    assert {:ok, _} = Muro.Gen.generate(manifest, muro_dir, version)
    assert :ok == Muro.Gen.check(manifest, muro_dir, version)

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-n",
        "PricingInterop",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    unit = Path.join(proj, "UnitTest1.cs")
    if File.regular?(unit), do: File.rm!(unit)

    File.write!(Path.join(proj, "PricingTests.cs"), cs_src)

    File.write!(Path.join(proj, "PricingHost.cs"), """
    #pragma warning disable CS1591, CA1707
    namespace MyApp
    {
        using MV = global::pricingTests.MuroValues;

        public static class PricingHost
        {
            public static bool is_zero(ulong n) => n == 0UL;
            public static bool neg_bool(bool b) => !b;
            public static bool p_bool() => true;
            public static bool q_bool() => true;

            public static MV.IMuroColor color_of(bool b) =>
                b
                    ? new MV.red_()
                    : new MV.box_<global::System.Numerics.BigInteger>(new global::System.Numerics.BigInteger(2));

            public static MV.mk_<ulong, ulong> point_of(ulong x, ulong y) =>
                new MV.mk_<ulong, ulong>(x, y);

            public static MV.IMuroList list_of(ulong n) =>
                n == 0UL
                    ? new MV.nil_()
                    : new MV.cons_<global::System.Numerics.BigInteger, MV.IMuroList>(
                        new global::System.Numerics.BigInteger(1),
                        new MV.cons_<global::System.Numerics.BigInteger, MV.IMuroList>(
                            new global::System.Numerics.BigInteger(2),
                            new MV.nil_()
                        )
                    );

            public static MV.IMuroList empty_list() => new MV.nil_();

            public static MV.IMuroTree tree_of() =>
                new MV.node_<MV.IMuroTree, MV.IMuroTree>(
                    new MV.leaf_<ulong>(1UL),
                    new MV.node_<MV.IMuroTree, MV.IMuroTree>(
                        new MV.leaf_<ulong>(2UL),
                        new MV.leaf_<ulong>(3UL)
                    )
                );

            public static MV.IMuroOpt opt_none() => new MV.MuroNone();
            public static MV.IMuroOpt opt_some(byte x) => new MV.MuroSome<byte>(x);
            public static MV.IMuroOpt opt_nested_none() => new MV.MuroSome<MV.IMuroOpt>(new MV.MuroNone());
            public static MV.IMuroOpt opt_nested_some() => new MV.MuroSome<MV.IMuroOpt>(new MV.MuroSome<byte>((byte)5));
            public static (MV.IMuroList, MV.IMuroColor) pair_ifaces() => (new MV.nil_(), new MV.red_());
            public static MV.IMuroChoice user_choice() => new MV.IMuroOpt_2();
        }
    }
    """)

    csproj = Path.join(proj, "PricingInterop.csproj")

    strict_props = """
        <AnalysisLevel>latest-all</AnalysisLevel>
        <EnforceCodeStyleInBuild>true</EnforceCodeStyleInBuild>
        <GenerateDocumentationFile>true</GenerateDocumentationFile>
        <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
      </PropertyGroup>
    """

    File.write!(
      csproj,
      csproj |> File.read!() |> String.replace("  </PropertyGroup>", strict_props, global: false)
    )

    {build_out, build_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert build_code == 0, build_out
    assert build_out =~ "0 Warning(s)"
    assert build_out =~ "0 Error(s)"

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+17,\s+Skipped:\s+0/

    # Verify a wrong bool result fails Assert.True.
    host_path = Path.join(proj, "PricingHost.cs")

    File.write!(
      host_path,
      host_path
      |> File.read!()
      |> String.replace(
        "public static bool is_zero(ulong n) => n == 0UL;",
        "public static bool is_zero(ulong n) => false;"
      )
    )

    {_rb, rb_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert rb_code == 0
    {fail_out, fail_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert fail_code != 0
    assert fail_out =~ "Failed!"
  end

  defp cs(text) do
    case CSharpTest.print_value({:slit, text}, []) do
      {:ok, src} -> src
    end
  end

  defp fact_names(source) do
    Regex.scan(~r/public void ([@A-Za-z_][A-Za-z0-9_]*)\(\)/, source)
    |> Enum.map(fn [_, name] -> name end)
  end

  defp capture_emit(args) do
    ref = make_ref()
    parent = self()

    capture_io(:stderr, fn ->
      out = capture_io(fn -> Mix.Tasks.Muro.Emit.run(args) end)
      send(parent, {ref, out})
    end)
    |> then(fn err ->
      receive do
        {^ref, out} -> {out, err}
      end
    end)
  end

  defp book(name, source) do
    dir = tmp_dir()
    {dir, write_book(dir, name, source)}
  end

  defp write_book(dir, name, source) do
    path = Path.join(dir, name)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, source)
    path
  end

  defp check_error(dir, args \\ ["--check"]) do
    in_dir(dir, fn ->
      assert_raise Mix.Error, fn -> Mix.Tasks.Muro.Gen.run(args) end
    end).message
  end

  defp in_dir(dir, fun), do: File.cd!(dir, fun)

  defp capture(fun) do
    fun
    |> ExUnit.CaptureIO.capture_io()
    |> Muro.Test.MixOutput.drop_project_headers()
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_csharp_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp dotnet(args), do: Muro.Test.Dotnet.cmd(args)
end
