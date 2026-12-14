defmodule Muro.EmitFSharpSuiteTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Emit.FSharpTest

  # Same availability probe as the C# suite. The live test is skipped
  # when no SDK answers, including in CI. The workflow files are not
  # the place that installs the SDK.
  @dotnet_skip if(Muro.Test.Dotnet.sdk_available?(),
                 do: false,
                 else: "dotnet SDK is not available"
               )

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

  # A constructor and a definition share one namespace, so `_` as a
  # case and `_` as evidence are two books.
  @marks """
  data Mark : Type where
    _red : Mark
    _Red : Mark
    _ : Mark
  def low : run Mark := _red
  def low-ok : evidence {low ≡ _red : Mark} := refl
  def cap : run Mark := _Red
  def cap-ok : evidence {cap ≡ _Red : Mark} := refl
  def bare : run Mark := _
  def bare-ok : evidence {bare ≡ _ : Mark} := refl
  """

  @wild """
  def zero : run Nat := 0
  def _ : evidence {zero ≡ 0 : Nat} := refl
  """

  test "a hyphen folds, an object method gains a trailing underscore, and a keyword is backticked" do
    assert FSharpTest.ident("round-ok") == "round_ok"
    assert FSharpTest.ident("class") == "``class``"
    assert FSharpTest.ident("class_") == "class_"
    assert FSharpTest.ident("Equals") == "Equals_"
    assert FSharpTest.ident("record") == "record"
    assert FSharpTest.ident("field") == "field"
    assert FSharpTest.ident("extension") == "extension"
    assert FSharpTest.ident("allows") == "allows"
    assert FSharpTest.ident("2nd") == "muro_2nd"
    assert FSharpTest.ident("GetHashCode") == "GetHashCode_"
    assert FSharpTest.ident("red") == "red"
    assert FSharpTest.ident("_red") == "_red"
    assert FSharpTest.ident("_Red") == "_Red"
    assert FSharpTest.ident("_") == "``_``"
    assert FSharpTest.type_ident("Equals") == "Equals"
    assert FSharpTest.type_ident("record") == "record"
    assert FSharpTest.type_ident("field") == "field"
    assert FSharpTest.type_ident("extension") == "extension"
    assert FSharpTest.type_ident("allows") == "allows"
    assert FSharpTest.type_ident("class") == "``class``"
    assert FSharpTest.type_ident("red") == "red"
    assert FSharpTest.type_ident("_red") == "_red"
    assert FSharpTest.type_ident("_Red") == "_Red"
    assert FSharpTest.type_ident("_") == "``_``"
    assert FSharpTest.module_name("rounding.muro") == "roundingTests"
    assert FSharpTest.module_name("/tmp/word-kind.muro") == "word_kindTests"
    assert FSharpTest.module_name("class.muro") == "classTests"
    assert FSharpTest.module_name("2nd.muro") == "muro_2ndTests"
    assert FSharpTest.impl_type("rounding.muro") == "rounding"
    assert FSharpTest.impl_type("class.muro") == "``class``"
    assert FSharpTest.impl_type("2nd.muro") == "muro_2nd"
    assert FSharpTest.module_name?("Host.Rounding")
    assert FSharpTest.module_name?("``class``")
    assert FSharpTest.module_name?("``let``")
    assert FSharpTest.module_name?("record")
    assert FSharpTest.module_name?("Host.``class``")
    refute FSharpTest.module_name?("class")
    refute FSharpTest.module_name?("let")
    refute FSharpTest.module_name?("1bad")
    refute FSharpTest.module_name?(".Rounding")
    refute FSharpTest.module_name?("Rounding.")
    refute FSharpTest.module_name?("")
    refute FSharpTest.module_name?("_")
    assert FSharpTest.module_name?("``_``")
  end

  test "print_value renders the host literals" do
    assert FSharpTest.print_value(:ze, []) == {:ok, "MuroValues.MuroNat(\"0\")"}
    assert FSharpTest.print_value({:nat, 2}, []) == {:ok, "MuroValues.MuroNat(\"2\")"}

    assert FSharpTest.print_value({:nat, 18_446_744_073_709_551_616}, []) ==
             {:ok, "MuroValues.MuroNat(\"18446744073709551616\")"}

    assert FSharpTest.print_value(:one, []) == {:ok, "MuroValues.Unit"}

    assert FSharpTest.print_value({:pair, {:nat, 1}, {:nat, 2}}, []) ==
             {:ok, "(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\"))"}

    assert FSharpTest.print_value({:word, {:lit, :u8, 5}, []}, []) == {:ok, "5uy"}
    assert FSharpTest.print_value({:word, {:lit, :u8, 255}, []}, []) == {:ok, "255uy"}
    assert FSharpTest.print_value({:word, {:lit, :u32, 5}, []}, []) == {:ok, "5u"}

    assert FSharpTest.print_value({:word, {:lit, :u64, 18_446_744_073_709_551_615}, []}, []) ==
             {:ok, "18446744073709551615UL"}

    assert FSharpTest.print_value({:word, {:lit, :i64, 18_446_744_073_709_551_615}, []}, []) ==
             {:ok, "-1L"}

    assert FSharpTest.print_value({:word, {:lit, :i64, 9_223_372_036_854_775_808}, []}, []) ==
             {:ok, "System.Int64.MinValue"}

    assert FSharpTest.print_value({:word, true, []}, []) == {:ok, "true"}
    assert FSharpTest.print_value({:word, false, []}, []) == {:ok, "false"}

    assert FSharpTest.print_value({:word, :none, []}, []) == {:ok, "MuroValues.MuroNone"}

    assert FSharpTest.print_value({:word, :some, [{:word, {:lit, :u8, 5}, []}]}, []) ==
             {:ok, "MuroValues.MuroSome(5uy)"}

    assert FSharpTest.print_value({:slit, "hi"}, []) == {:ok, "\"hi\""}
    assert FSharpTest.print_value({:slit, "a\"b"}, []) == {:ok, "\"a\\\"b\""}

    assert FSharpTest.print_value({:blit, "ab"}, []) ==
             {:ok, "MuroValues.MuroBytes(\"6162\")"}

    assert FSharpTest.print_value({:blit, <<255>>}, []) ==
             {:ok, "MuroValues.MuroBytes(\"ff\")"}

    assert FSharpTest.print_value({:atom, "red"}, []) ==
             {:ok, "MuroValues.MuroAtom(\"red\")"}

    assert FSharpTest.print_value({:lam, :affine, :nat, "n", :ze}, []) == {:error, :function}
    assert FSharpTest.print_value({:unf, :ze, :ze}, []) == {:error, :stream}
    assert FSharpTest.print_value({:addi, :ze, :ze}, []) == {:error, :machine}
  end

  test "a book with n closed equations emits n facts, and words are literals" do
    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: source, skips: skips, tests: tests}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro")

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

    assert source =~ "module roundingTests\n"
    assert source =~ "open System.Globalization"
    assert source =~ "open Xunit"
    refute source =~ "using "
    refute source =~ "byte[]"
    refute source =~ "MuroAtom"

    assert source =~ "type Unit = | Unit"
    assert source =~ "type MuroBytes = | MuroBytes of string"
    assert source =~ "type MuroNone = | MuroNone"
    assert source =~ "type MuroSome<'T0> = | MuroSome of 'T0"
    refute source =~ "MuroWBool"

    assert source =~
             "let MuroNat (digits: string) : bigint =\n        bigint.Parse(digits, NumberStyles.None, CultureInfo.InvariantCulture)"

    assert source =~ "[<RequireQualifiedAccess>]\n    type red = | red"
    assert source =~ "type box<'T0> = | box of 'T0"
    assert source =~ "type nil = | nil"
    assert source =~ "type cons<'T0, 'T1> = | cons of 'T0 * 'T1"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"))"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"2\"), MuroValues.MuroNat(\"2\"))"

    assert source =~ "Assert.Equal(MuroValues.Unit, MuroValues.Unit)"
    assert source =~ "Assert.Equal(MuroValues.red.red, MuroValues.red.red)"

    assert source =~
             "Assert.Equal(MuroValues.box.box(MuroValues.MuroNat(\"2\")), MuroValues.box.box(MuroValues.MuroNat(\"2\")))"

    assert source =~
             "Assert.Equal((MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\")), (MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\")))"

    assert source =~ "Assert.Equal(5uy, 5uy)"
    assert source =~ "Assert.Equal(-1L, -1L)"

    assert source =~ "Assert.Equal(true, true)"

    assert source =~ "Assert.Equal(MuroValues.MuroNone, MuroValues.MuroNone)"

    assert source =~
             "Assert.Equal(MuroValues.MuroSome(5uy), MuroValues.MuroSome(5uy))"

    assert source =~ "Assert.Equal(\"hi\", \"hi\")"

    assert source =~
             "Assert.Equal(MuroValues.MuroBytes(\"6162\"), MuroValues.MuroBytes(\"6162\"))"

    assert source =~
             "Assert.Equal(MuroValues.cons.cons(MuroValues.MuroNat(\"1\"), MuroValues.nil.nil), MuroValues.cons.cons(MuroValues.MuroNat(\"1\"), MuroValues.nil.nil))"

    refute source =~ "keep("

    keep = hd(skips)
    reason = "#{keep.name} (#{keep.file}:#{keep.line}): #{keep.reason}"
    assert source =~ "Skip = #{fs(reason)}"
    assert source =~ "let keep_eq () ="
    assert source =~ "    ()"

    assert source =~
             ~r/^\/\/ #{Regex.escape(keep.file)}:#{keep.line} keep-eq\n\[<Fact\(DisplayName = #{Regex.escape(fs("#{keep.file}:#{keep.line} keep-eq"))}/m

    assert source =~ "let MURO_BOOK = #{fs(Muro.Gen.book_hash(dir, "rounding.muro"))}"

    refute source =~ dir

    assert {:ok, %{source: again}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro")

    assert again == source

    {:ok, ex} = Muro.emit_exunit(path, RoundingTest, root: dir, book: "rounding.muro")
    assert ex.tests + length(ex.skips) == length(@names)
    assert "neg-ok" in Enum.map(ex.skips, & &1.name)
    refute Enum.any?(skips, &(&1.name == "neg-ok"))

    {stdout, stderr} = capture_emit([path, "--backend", "fsharp-test"])
    assert stdout =~ "module roundingTests\n"
    assert stderr =~ "#{tests} tests, #{length(skips)} skipped"
    assert stderr =~ "skipped keep-eq ("
    assert stderr =~ "): argument 1 normal form is a stream"
  end

  test "--impl names the module, and a bare keyword is refused" do
    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: source, tests: 15, skips: skips}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro", impl: "Host.Rounding")

    assert length(skips) == 1
    assert source =~ "Each fact calls Host.Rounding."

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"1\"), Host.Rounding.round(MuroValues.MuroNat(\"1\")))"

    assert source =~ "Assert.Equal(MuroValues.Unit, Host.Rounding.unit())"
    assert source =~ "Assert.Equal(MuroValues.Unit, Host.Rounding.``class``())"
    refute source =~ "MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\")"

    assert {:error, "impl must be an F# module name, got: \"class\""} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro", impl: "class")

    assert {:raise, "", "--impl must be an F# module name, got: \"class\""} =
             Muro.CLI.Emit.run([path, "--backend", "fsharp-test", "--impl", "class"])

    assert {:raise, "", "--node writes the placement calls"} =
             Muro.CLI.Emit.run([path, "--backend", "fsharp-test", "--node", "a"])
  end

  test "fsharp-test accepts an unsupplied param and --imports" do
    {dir, path} = book("lib.muro", @open_param)

    assert {:error, refused} = Muro.emit_file(path, Lib)
    assert refused =~ "param p is supplied by a file that imports this one"

    assert {:ok, %{tests: 1, skips: [], source: source}} =
             Muro.emit_fsharp_test(path, root: dir, book: "lib.muro")

    assert source =~ "Assert.Equal(MuroValues.MuroNat(\"0\"), global.lib.p())"
    assert source =~ "module libTests\n"

    write_book(dir, "use.muro", """
    import "lib.muro"
    def q : run Nat := 0
    def q-ok : evidence {q ≡ 0 : Nat} := refl
    """)

    use = Path.join(dir, "use.muro")

    assert {:ok, %{tests: 1, skips: []}} =
             Muro.emit_fsharp_test(use, root: dir, book: "use.muro")

    assert {:ok, %{tests: 2, skips: [], source: imported}} =
             Muro.emit_fsharp_test(use, root: dir, book: "use.muro", imports: true)

    assert imported =~ "use.muro:"
    assert imported =~ "q-ok"
    assert imported =~ "lib.muro:"
    assert imported =~ "held"
    assert imported =~ "global.``use``.p()"
  end

  test "a finished object method does not collide with an evidence of that spelling" do
    {dir, path} = book("idents.muro", @idents)

    assert {:ok, %{source: source, tests: 11, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "idents.muro")

    assert fact_names(source) == [
             "Equals_",
             "Equals__2",
             "``class``",
             "class_",
             "MURO_BOOK_2",
             "mark_ok",
             "bare_ok",
             "natc_ok",
             "boxv_ok",
             "nestv_ok",
             "tag_ok"
           ]

    assert source =~ "MuroValues.record.record"
    assert source =~ "MuroValues.MuroBytes_2"
    assert source =~ "MuroValues.MuroNat_2"
    assert source =~ "MuroValues.Values"
    assert source =~ "MuroValues.MuroValues_2"
    assert source =~ "MuroValues.MuroAtom(\"red\")"
    assert source =~ "[<RequireQualifiedAccess>]\n    type record = | record"
    assert source =~ "type MuroBytes_2 = | MuroBytes_2"
    assert source =~ "type MuroNat_2 = | MuroNat_2"
    assert source =~ "type Values = | Values"
    assert source =~ "type MuroValues_2 = | MuroValues_2"
    refute source =~ "let Equals () ="
    refute source =~ "let MURO_BOOK () ="
    refute source =~ "let MuroValues () ="
    refute source =~ "type MuroBytes ="
    refute source =~ "type MuroValues ="

    assert {:ok, %{source: baked, tests: 11}} =
             Muro.emit_fsharp_test(path, root: dir, book: "idents.muro", impl: "Host.Idents")

    assert fact_names(baked) == fact_names(source)
    assert baked =~ "Host.Idents.zero()"
  end

  test "words, a Nat above ulong, and a union inside a pair are literals" do
    {dir, path} = book("shapes.muro", @shapes)

    assert {:ok, %{source: source, tests: 7, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "shapes.muro")

    assert source =~ "Assert.Equal(5u, 5u)"
    assert source =~ "Assert.Equal(5UL, 5UL)"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"18446744073709551616\"), MuroValues.MuroNat(\"18446744073709551616\"))"

    assert source =~ "Assert.Equal(System.Int64.MinValue, System.Int64.MinValue)"
    assert source =~ "Assert.Equal(\"a\\\"b\", \"a\\\"b\")"

    assert source =~
             "Assert.Equal(MuroValues.MuroBytes(\"ff\"), MuroValues.MuroBytes(\"ff\"))"

    assert source =~
             "Assert.Equal((MuroValues.MuroNat(\"1\"), MuroValues.red.red), (MuroValues.MuroNat(\"1\"), MuroValues.red.red))"
  end

  test "a leading underscore is a qualified case, and a bare underscore is backticked" do
    {dir, path} = book("marks.muro", @marks)

    assert {:ok, %{source: source, tests: 3, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "marks.muro")

    assert source =~ "[<RequireQualifiedAccess>]\n    type _red = | _red"
    assert source =~ "[<RequireQualifiedAccess>]\n    type _Red = | _Red"
    assert source =~ "[<RequireQualifiedAccess>]\n    type ``_`` = | ``_``"
    assert source =~ "Assert.Equal(MuroValues._red._red, MuroValues._red._red)"
    assert source =~ "Assert.Equal(MuroValues._Red._Red, MuroValues._Red._Red)"
    assert source =~ "Assert.Equal(MuroValues.``_``.``_``, MuroValues.``_``.``_``)"
    refute source =~ "type _ = | _"
    refute source =~ "let _ () ="

    wild = write_book(dir, "wild.muro", @wild)

    assert {:ok, %{source: wild_src, tests: 1, skips: []}} =
             Muro.emit_fsharp_test(wild, root: dir, book: "wild.muro")

    assert fact_names(wild_src) == ["``_``"]
    assert wild_src =~ "let ``_`` () ="
    refute wild_src =~ "let _ () ="
  end

  test "a book with no equation is a module and no fact" do
    {dir, path} = book("idle.muro", "def idle : run Nat := 0\n")

    assert {:ok, %{source: source, tests: 0, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "idle.muro")

    assert source =~ "module idleTests\n"
    assert source =~ "let MURO_BOOK = "
    refute source =~ "Fact"
    refute source =~ "module MuroValues"
    refute source =~ "open "
  end

  @values_host """
  param p : run Nat
  param p-is : evidence {p ≡ 0 : Nat}
  def held : evidence {p ≡ 0 : Nat} := p-is
  def zero : run Nat := 0
  def zero-ok : evidence {zero ≡ 0 : Nat} := refl
  """

  test "a stem or --impl named Values is not shadowed by the helper module" do
    {dir, path} = book("Values.muro", @values_host)

    assert {:ok, %{source: source, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "Values.muro")

    assert source =~ "module MuroValues ="
    refute source =~ "module Values\n"
    assert source =~ "module ValuesTests\n"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.p())"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"))"

    refute source =~ ", Values.p()"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "Values.muro", impl: "Values")

    assert baked =~ "Each fact calls Values."
    assert baked =~ "module MuroValues ="

    assert baked =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.p())"

    assert baked =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.zero())"

    refute baked =~ ", Values.p()"
    refute baked =~ ", Values.zero()"
  end

  test "a stem or --impl named MuroValues is written global. so it is not the helper module" do
    {dir, path} = book("MuroValues.muro", @values_host)

    assert {:ok, %{source: source, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "MuroValues.muro")

    assert source =~ "module MuroValues ="
    assert source =~ "module MuroValuesTests\n"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.p())"

    assert source =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"))"

    refute source =~ ", MuroValues.p()"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "MuroValues.muro", impl: "MuroValues")

    assert baked =~ "Each fact calls MuroValues."
    assert baked =~ "module MuroValues ="

    assert baked =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.p())"

    assert baked =~
             "Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.zero())"

    refute baked =~ ", MuroValues.p()"
    refute baked =~ ", MuroValues.zero()"
  end

  test "mix muro.gen writes an F# file and --check sees drift" do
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
        {"priv/muro/round.muro", "test/rounding_test.fs",
         [kind: :fsharp_test, impl: "Host.Rounding"]}
      ]
    ]
    """)

    output =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run([]) end)
      end)

    assert output =~ "written test/rounding_test.fs\n"
    assert output =~ "skipped test/rounding_test.fs: step-ok (priv/muro/round.muro:"

    suite = File.read!(Path.join(dir, "test/rounding_test.fs"))
    assert {:ok, header} = Muro.Gen.parse_header(suite)
    assert header.book == "priv/muro/round.muro"
    assert header.version == Mix.Tasks.Muro.version()
    assert header.book_hash == Muro.Gen.book_hash(dir, "priv/muro/round.muro")
    assert header.body_hash == Muro.Gen.body_hash(header.body)
    assert header.body =~ "let round_ok () ="
    assert header.body =~ "Skip = "
    assert header.body =~ "Host.Rounding.round("
    assert suite =~ "// Generated by Muro #{Mix.Tasks.Muro.version()}"
    refute suite =~ dir

    again =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run([]) end)
      end)

    assert again =~ "unchanged test/rounding_test.fs\n"
    assert File.read!(Path.join(dir, "test/rounding_test.fs")) == suite

    check =
      in_dir(dir, fn ->
        capture(fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end)
      end)

    assert check == "ok\n"

    File.write!(
      Path.join(dir, "test/rounding_test.fs"),
      String.replace(suite, "Rounding", "Other", global: false)
    )

    assert check_error(dir) =~ "hand-edited target"

    File.write!(Path.join(dir, "test/rounding_test.fs"), suite)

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
    marks = write_book(dir, "marks.muro", @marks)
    wild = write_book(dir, "wild.muro", @wild)

    assert {:ok, %{source: rounding, tests: round_n, skips: round_skips}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro")

    assert {:ok, %{source: shapes_src, tests: shapes_n, skips: []}} =
             Muro.emit_fsharp_test(shapes, root: dir, book: "shapes.muro")

    assert {:ok, %{source: idents_src, tests: idents_n, skips: []}} =
             Muro.emit_fsharp_test(idents, root: dir, book: "idents.muro")

    assert {:ok, %{source: values_src, tests: values_n, skips: []}} =
             Muro.emit_fsharp_test(values, root: dir, book: "Values.muro")

    assert {:ok, %{source: muro_values_src, tests: muro_values_n, skips: []}} =
             Muro.emit_fsharp_test(muro_values, root: dir, book: "MuroValues.muro")

    assert {:ok, %{source: marks_src, tests: marks_n, skips: []}} =
             Muro.emit_fsharp_test(marks, root: dir, book: "marks.muro")

    assert {:ok, %{source: wild_src, tests: wild_n, skips: []}} =
             Muro.emit_fsharp_test(wild, root: dir, book: "wild.muro")

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-lang",
        "F#",
        "-n",
        "Probe",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out

    template = Path.join(proj, "Tests.fs")
    if File.regular?(template), do: File.rm!(template)

    File.write!(Path.join(proj, "ValuesHost.fs"), """
    module Values

    let p () : bigint = 0I
    """)

    File.write!(Path.join(proj, "MuroValuesHost.fs"), """
    module MuroValues

    let p () : bigint = 0I
    """)

    File.write!(Path.join(proj, "Rounding.fs"), rounding)
    File.write!(Path.join(proj, "Shapes.fs"), shapes_src)
    File.write!(Path.join(proj, "Idents.fs"), idents_src)
    File.write!(Path.join(proj, "ValuesBook.fs"), values_src)
    File.write!(Path.join(proj, "MuroValuesBook.fs"), muro_values_src)
    File.write!(Path.join(proj, "Marks.fs"), marks_src)
    File.write!(Path.join(proj, "Wild.fs"), wild_src)

    fsproj = Path.join(proj, "Probe.fsproj")

    compile =
      [
        "ValuesHost.fs",
        "MuroValuesHost.fs",
        "Rounding.fs",
        "Shapes.fs",
        "Idents.fs",
        "ValuesBook.fs",
        "MuroValuesBook.fs",
        "Marks.fs",
        "Wild.fs"
      ]
      |> Enum.map_join("\n", &"    <Compile Include=\"#{&1}\" />")

    File.write!(
      fsproj,
      fsproj
      |> File.read!()
      |> String.replace(~r/[ \t]*<Compile Include="Tests\.fs"\s*\/>/, compile)
    )

    {build_out, build_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert build_code == 0, build_out
    assert build_out =~ "0 Warning(s)"
    assert build_out =~ "0 Error(s)"

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out

    passed = round_n + shapes_n + idents_n + values_n + muro_values_n + marks_n + wild_n
    skipped = length(round_skips)

    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+#{passed},\s+Skipped:\s+#{skipped}/

    broken =
      String.replace(
        rounding,
        "Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"))",
        "Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"1\"))",
        global: false
      )

    assert broken != rounding
    File.write!(Path.join(proj, "Rounding.fs"), broken)

    {_rebuild, rebuild_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert rebuild_code == 0

    {fail_out, fail_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert fail_code != 0
    assert fail_out =~ "Failed!"
  end

  defp fs(text) do
    case FSharpTest.print_value({:slit, text}, []) do
      {:ok, src} -> src
    end
  end

  defp fact_names(source) do
    Regex.scan(~r/^let (``[^`]+``|[A-Za-z_][A-Za-z0-9_]*) \(\) =/m, source)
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
    dir = Path.join(System.tmp_dir!(), "muro_fsharp_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp dotnet(args), do: Muro.Test.Dotnet.cmd(args)
end
