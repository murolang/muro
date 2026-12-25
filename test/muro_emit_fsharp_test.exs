defmodule Muro.EmitFSharpSuiteTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.Emit.FSharpTest

  # Same availability probe as the C# suite. The live tests are skipped
  # when no SDK answers. `MURO_REQUIRE_DOTNET=1` fails the suite instead,
  # which is what the .NET CI job sets.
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
    assert FSharpTest.ident("params") == "``params``"
    assert FSharpTest.ident("__LINE__") == "``__LINE__``"
    assert FSharpTest.ident("__SOURCE_FILE__") == "``__SOURCE_FILE__``"
    assert FSharpTest.ident("__SOURCE_DIRECTORY__") == "``__SOURCE_DIRECTORY__``"
    assert FSharpTest.type_ident("Equals") == "Equals"
    assert FSharpTest.type_ident("params") == "``params``"
    assert FSharpTest.type_ident("__LINE__") == "``__LINE__``"
    assert FSharpTest.type_ident("__SOURCE_FILE__") == "``__SOURCE_FILE__``"
    assert FSharpTest.type_ident("__SOURCE_DIRECTORY__") == "``__SOURCE_DIRECTORY__``"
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
    refute FSharpTest.module_name?("params")
    assert FSharpTest.module_name?("``params``")
    refute FSharpTest.module_name?("__LINE__")
    assert FSharpTest.module_name?("``__LINE__``")
  end

  test "print_value renders the host literals" do
    assert FSharpTest.print_value(:ze, []) == {:ok, "MuroValues.MuroNat(\"0\")"}
    assert FSharpTest.print_value({:nat, 2}, []) == {:ok, "MuroValues.MuroNat(\"2\")"}

    assert FSharpTest.print_value({:nat, 18_446_744_073_709_551_616}, []) ==
             {:ok, "MuroValues.MuroNat(\"18446744073709551616\")"}

    assert FSharpTest.print_value(:one, []) == {:ok, "()"}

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
             {:ok, "global.System.Int64.MinValue"}

    assert FSharpTest.print_value({:word, true, []}, []) == {:ok, "true"}
    assert FSharpTest.print_value({:word, false, []}, []) == {:ok, "false"}

    assert FSharpTest.print_value({:word, :none, []}, []) == {:ok, "Option<obj>.None"}

    assert FSharpTest.print_value({:word, :none, []}, [], impl: "MyApp.Pricing") ==
             {:ok, "None"}

    assert FSharpTest.print_value({:word, :some, [{:word, {:lit, :u8, 5}, []}]}, []) ==
             {:ok, "Some(5uy)"}

    assert FSharpTest.print_value({:slit, "hi"}, []) == {:ok, "\"hi\""}
    assert FSharpTest.print_value({:slit, "a\"b"}, []) == {:ok, "\"a\\\"b\""}

    assert FSharpTest.print_value({:blit, "ab"}, []) ==
             {:ok, "MuroValues.MuroBytes(\"6162\")"}

    assert FSharpTest.print_value({:blit, <<255>>}, []) ==
             {:ok, "MuroValues.MuroBytes(\"ff\")"}

    assert FSharpTest.print_value({:atom, "red"}, []) ==
             {:ok, "\"red\""}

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

    assert source =~ "module roundingTests\n\n"
    refute source =~ "open System.Globalization"
    refute source =~ "open Xunit"
    refute source =~ "using "
    refute source =~ "MuroAtom"
    refute source =~ "type Unit"
    refute source =~ "MuroNone"
    refute source =~ "MuroSome"
    refute source =~ "MuroWBool"

    assert source =~ """
               let MuroBytes (hex: string) : byte[] =
                   global.System.Convert.FromHexString(hex)
           """

    assert source =~ """
               let MuroNat (digits: string) : bigint =
                   bigint.Parse(
                       digits,
                       global.System.Globalization.NumberStyles.None,
                       global.System.Globalization.CultureInfo.InvariantCulture
                   )
           """

    assert source =~ "[<RequireQualifiedAccess>]\n    type red = | red"
    assert source =~ "type box<'T0> = box of 'T0"
    assert source =~ "type nil = | nil"
    assert source =~ "type cons<'T0, 'T1> = cons of 'T0 * 'T1"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"))"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"2\"), MuroValues.MuroNat(\"2\"))"

    assert source =~ "let unit_ok () = global.Xunit.Assert.Equal((), ())"
    assert source =~ "global.Xunit.Assert.Equal(MuroValues.red.red, MuroValues.red.red)"

    assert source =~
             "global.Xunit.Assert.Equal(\n        MuroValues.box.box (MuroValues.MuroNat(\"2\")),\n        MuroValues.box.box (MuroValues.MuroNat(\"2\"))\n    )"

    assert source =~
             "global.Xunit.Assert.Equal(\n        (MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\")),\n        (MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"2\"))\n    )"

    assert source =~ "let bite_ok () = global.Xunit.Assert.Equal(5uy, 5uy)"
    assert source =~ "let neg_ok () = global.Xunit.Assert.Equal(-1L, -1L)"

    assert source =~ "let flag_ok () = global.Xunit.Assert.Equal(true, true)"

    assert source =~ "global.Xunit.Assert.Equal(Option<obj>.None, Option<obj>.None)"

    assert source =~ "global.Xunit.Assert.Equal(Some(5uy), Some(5uy))"

    assert source =~ "let say_ok () = global.Xunit.Assert.Equal(\"hi\", \"hi\")"

    assert source =~
             "global.Xunit.Assert.Equal<byte[]>(MuroValues.MuroBytes(\"6162\"), MuroValues.MuroBytes(\"6162\"))"

    assert source =~
             "global.Xunit.Assert.Equal(\n        MuroValues.cons.cons (MuroValues.MuroNat(\"1\"), MuroValues.nil.nil),\n        MuroValues.cons.cons (MuroValues.MuroNat(\"1\"), MuroValues.nil.nil)\n    )"

    refute source =~ "keep("

    keep = hd(skips)
    reason = "#{keep.name} (#{keep.file}:#{keep.line}): #{keep.reason}"
    assert source =~ "Skip = #{fs(reason)}"
    assert source =~ "let keep_eq () = ()"

    assert source =~
             ~r/^\/\/ #{Regex.escape(keep.file)}:#{keep.line} keep-eq\n\[<global\.Xunit\.Fact\(DisplayName = #{Regex.escape(fs("#{keep.file}:#{keep.line} keep-eq"))}/m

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
    assert stdout =~ "module roundingTests\n\n"
    assert String.ends_with?(stdout, "\n")
    refute String.ends_with?(stdout, "\n\n")
    assert stderr =~ "#{tests} tests, #{length(skips)} skipped"
    assert stderr =~ "skipped keep-eq ("
    assert stderr =~ "): argument 1 normal form is a stream"

    {:ok, cli_stdout, _cli_stderr} = Muro.CLI.Emit.run([path, "--backend", "fsharp-test"])
    assert String.ends_with?(cli_stdout, "\n")
    refute String.ends_with?(cli_stdout, "\n\n")
  end

  test "--impl names the module, and a bare keyword is refused" do
    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: source, tests: 15, skips: skips}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro", impl: "Host.Rounding")

    assert length(skips) == 1
    assert source =~ "Each fact calls Host.Rounding."

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), global.Host.Rounding.round (MuroValues.MuroNat(\"1\")))"

    assert source =~ "global.Xunit.Assert.Equal((), global.Host.Rounding.unit ())"

    assert source =~ "global.Xunit.Assert.Equal((), global.Host.Rounding.``class`` ())"

    assert source =~ "global.Xunit.Assert.Equal(None, global.Host.Rounding.hole ())"
    assert source =~ "global.Xunit.Assert.Equal(Some(5uy), global.Host.Rounding.hit ())"

    assert source =~
             "global.Xunit.Assert.Equal(global.Host.Rounding.Color.red, global.Host.Rounding.paint ())"

    assert source =~
             "global.Host.Rounding.Color.box (MuroValues.MuroNat(\"2\"))"

    assert source =~
             "global.Host.Rounding.List.cons (MuroValues.MuroNat(\"1\"), global.Host.Rounding.List.nil)"

    assert source =~
             "global.Xunit.Assert.Equal<byte[]>(MuroValues.MuroBytes(\"6162\"), global.Host.Rounding.raw ())"

    refute source =~ "type red ="
    refute source =~ "type nil ="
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

    assert source =~ "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.lib.p ())"
    assert source =~ "module libTests\n\n"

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
    assert imported =~ "global.``use``.p ()"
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
    assert source =~ "global.Xunit.Assert.Equal(\"red\", \"red\")"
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
    assert baked =~ "global.Host.Idents.zero ()"
    assert baked =~ "global.Host.Idents.Wrap.MuroBytes"
    assert baked =~ "global.Host.Idents.Wrap.MuroValues"
    refute baked =~ "type MuroBytes_2"
  end

  test "words, a Nat above ulong, and a union inside a pair are literals" do
    {dir, path} = book("shapes.muro", @shapes)

    assert {:ok, %{source: source, tests: 7, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "shapes.muro")

    assert source =~ "let wide32_ok () = global.Xunit.Assert.Equal(5u, 5u)"
    assert source =~ "let wide64_ok () = global.Xunit.Assert.Equal(5UL, 5UL)"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"18446744073709551616\"), MuroValues.MuroNat(\"18446744073709551616\"))"

    assert source =~
             "global.Xunit.Assert.Equal(global.System.Int64.MinValue, global.System.Int64.MinValue)"

    assert source =~ "global.Xunit.Assert.Equal(\"a\\\"b\", \"a\\\"b\")"

    assert source =~
             "global.Xunit.Assert.Equal<byte[]>(MuroValues.MuroBytes(\"ff\"), MuroValues.MuroBytes(\"ff\"))"

    assert source =~
             "global.Xunit.Assert.Equal(\n        (MuroValues.MuroNat(\"1\"), MuroValues.red.red),\n        (MuroValues.MuroNat(\"1\"), MuroValues.red.red)\n    )"
  end

  test "a leading underscore is a qualified case, and a bare underscore is backticked" do
    {dir, path} = book("marks.muro", @marks)

    assert {:ok, %{source: source, tests: 3, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "marks.muro")

    assert source =~ "[<RequireQualifiedAccess>]\n    type _red = | _red"
    assert source =~ "[<RequireQualifiedAccess>]\n    type _Red = | _Red"
    assert source =~ "[<RequireQualifiedAccess>]\n    type ``_`` = | ``_``"
    assert source =~ "global.Xunit.Assert.Equal(MuroValues._red._red, MuroValues._red._red)"
    assert source =~ "global.Xunit.Assert.Equal(MuroValues._Red._Red, MuroValues._Red._Red)"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.``_``.``_``, MuroValues.``_``.``_``)"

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

    assert source =~ "module idleTests\n\n"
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
    assert source =~ "module ValuesTests\n\n"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.p ())"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"))"

    refute source =~ ", Values.p"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "Values.muro", impl: "Values")

    assert baked =~ "Each fact calls Values."
    assert baked =~ "module MuroValues ="

    assert baked =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.p ())"

    assert baked =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.Values.zero ())"

    refute baked =~ ", Values.p"
    refute baked =~ ", Values.zero"
  end

  test "a stem or --impl named MuroValues is written global. so it is not the helper module" do
    {dir, path} = book("MuroValues.muro", @values_host)

    assert {:ok, %{source: source, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "MuroValues.muro")

    assert source =~ "module MuroValues ="
    assert source =~ "module MuroValuesTests\n\n"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.p ())"

    assert source =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"0\"))"

    refute source =~ ", MuroValues.p"

    assert {:ok, %{source: baked, tests: 2, skips: []}} =
             Muro.emit_fsharp_test(path, root: dir, book: "MuroValues.muro", impl: "MuroValues")

    assert baked =~ "Each fact calls MuroValues."
    assert baked =~ "module MuroValues ="

    assert baked =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.p ())"

    assert baked =~
             "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), global.MuroValues.zero ())"

    refute baked =~ ", MuroValues.p"
    refute baked =~ ", MuroValues.zero"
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
    assert header.body =~ "global.Host.Rounding.round ("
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
        "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"1\"), MuroValues.MuroNat(\"1\"))",
        "global.Xunit.Assert.Equal(MuroValues.MuroNat(\"0\"), MuroValues.MuroNat(\"1\"))",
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

  test "unused MuroValues helpers are omitted in oracle mode and after skips" do
    {dir, oracle_path} =
      book("unused_oracle.muro", """
      data Color : Type where
        red : Color
      def f : run Π (c : Color) → U32 := λ (c : Color) → toU32 7
      def f-ok : evidence {f red ≡ toU32 7 : U32} := refl
      """)

    assert {:ok, %{source: oracle_src, tests: 1, skips: []}} =
             Muro.emit_fsharp_test(oracle_path, root: dir, book: "unused_oracle.muro")

    refute oracle_src =~ "module MuroValues"
    refute oracle_src =~ "red"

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
             Muro.emit_fsharp_test(skip_path, root: dir, book: "unused_skip.muro")

    refute skip_src =~ "module MuroValues"
    refute skip_src =~ "MuroNat"
    refute skip_src =~ "open "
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
             Muro.emit_fsharp_test(path, root: dir, book: "pwords.muro", impl: "WordHost")

    assert source =~ "global.WordHost.f_u8 5uy"
    assert source =~ "global.WordHost.f_u32 7u"
    assert source =~ "global.WordHost.f_u64 9UL"
    assert source =~ "global.WordHost.f_i64 (-1L)"
    assert source =~ "global.WordHost.f_wb true"
    assert source =~ "global.WordHost.f_opt (Some(3uy))"
    assert source =~ "global.WordHost.p64 ()"
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "shadowing names, reserved keywords, compiler literals, and word params build cleanly with dotnet" do
    dir = tmp_dir()

    shadow_path =
      write_book(dir, "shadow.muro", """
      def zero : run Nat := 0
      def bot : run I64 := toI64 9223372036854775808
      def Assert : evidence {zero ≡ 0 : Nat} := refl
      def Fact : evidence {zero ≡ 0 : Nat} := refl
      def Xunit : evidence {zero ≡ 0 : Nat} := refl
      def System : evidence {zero ≡ 0 : Nat} := refl
      def Host : evidence {zero ≡ 0 : Nat} := refl
      def bot-ok : evidence {bot ≡ toI64 9223372036854775808 : I64} := refl
      def params : evidence {zero ≡ 0 : Nat} := refl
      def __LINE__ : evidence {zero ≡ 0 : Nat} := refl
      def __SOURCE_FILE__ : evidence {zero ≡ 0 : Nat} := refl
      def __SOURCE_DIRECTORY__ : evidence {zero ≡ 0 : Nat} := refl
      """)

    mv_sub_path =
      write_book(dir, "mv_sub.muro", """
      data Box : Type where
        Sub : Box
        __LINE__ : Box
        __SOURCE_FILE__ : Box
        __SOURCE_DIRECTORY__ : Box
        params : Box
      def mk : run Box := Sub
      def mk-ok : evidence {mk ≡ Sub : Box} := refl
      def c1 : run Box := __LINE__
      def c1-ok : evidence {c1 ≡ __LINE__ : Box} := refl
      def c2 : run Box := __SOURCE_FILE__
      def c2-ok : evidence {c2 ≡ __SOURCE_FILE__ : Box} := refl
      def c3 : run Box := __SOURCE_DIRECTORY__
      def c3-ok : evidence {c3 ≡ __SOURCE_DIRECTORY__ : Box} := refl
      def c4 : run Box := params
      def c4-ok : evidence {c4 ≡ params : Box} := refl
      def zero : run Nat := 0
      def zero-ok : evidence {zero ≡ 0 : Nat} := refl
      """)

    pwords_path =
      write_book(dir, "pwords.muro", """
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

      param p64 : run U64
      param p64-ok : evidence {p64 ≡ toU64 42 : U64}
      def ok-p64 : evidence {p64 ≡ toU64 42 : U64} := p64-ok
      """)

    assert {:ok, %{source: shadow_src, tests: 10, skips: []}} =
             Muro.emit_fsharp_test(shadow_path, root: dir, book: "shadow.muro", impl: "Host.Sub")

    assert {:ok, %{source: mv_sub_src, tests: 6, skips: []}} =
             Muro.emit_fsharp_test(mv_sub_path, root: dir, book: "mv_sub.muro")

    assert {:ok, %{source: mv_impl_src, tests: 1, skips: []}} =
             Muro.emit_fsharp_test(
               write_book(dir, "mv_impl.muro", """
               data Box : Type where
                 Sub : Box
               def zero : run Nat := 0
               def zero-ok : evidence {zero ≡ 0 : Nat} := refl
               """),
               root: dir,
               book: "mv_impl.muro",
               impl: "MuroValues.Sub"
             )

    assert {:ok, %{source: pwords_src, tests: 6, skips: []}} =
             Muro.emit_fsharp_test(pwords_path, root: dir, book: "pwords.muro", impl: "WordHost")

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-lang",
        "F#",
        "-n",
        "Collisions",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    template = Path.join(proj, "Tests.fs")
    if File.regular?(template), do: File.rm!(template)

    File.write!(Path.join(proj, "HostSub.fs"), """
    namespace Host

    module Sub =
        let zero () : bigint = 0I
        let bot () : int64 = global.System.Int64.MinValue
    """)

    File.write!(Path.join(proj, "MvSubHost.fs"), """
    namespace MuroValues

    module Sub =
        let zero () : bigint = 0I
    """)

    File.write!(Path.join(proj, "WordHost.fs"), """
    module WordHost

    let f_u8 (x: byte) : byte = x
    let f_u32 (x: uint32) : uint32 = x
    let f_u64 (x: uint64) : uint64 = x
    let f_i64 (x: int64) : int64 = x
    let f_wb (x: bool) : bool = x
    let p64 () : uint64 = 42UL
    """)

    File.write!(Path.join(proj, "Shadow.fs"), shadow_src)
    File.write!(Path.join(proj, "MvSub.fs"), mv_sub_src)
    File.write!(Path.join(proj, "MvImpl.fs"), mv_impl_src)
    File.write!(Path.join(proj, "PWords.fs"), pwords_src)

    fsproj = Path.join(proj, "Collisions.fsproj")

    compile =
      [
        "HostSub.fs",
        "MvSubHost.fs",
        "WordHost.fs",
        "Shadow.fs",
        "MvSub.fs",
        "MvImpl.fs",
        "PWords.fs"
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
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+23,\s+Skipped:\s+0/
  end

  test "fsharp-test --namespace prefixes top-level module, validates names, and keeps default unchanged" do
    assert FSharpTest.namespace_name?("Acme")
    assert FSharpTest.namespace_name?("Acme.Billing")
    assert FSharpTest.namespace_name?("Acme.``class``")
    assert FSharpTest.namespace_name?("``module``.Tests")
    refute FSharpTest.namespace_name?("")
    refute FSharpTest.namespace_name?("class")
    refute FSharpTest.namespace_name?("let")
    refute FSharpTest.namespace_name?("params")
    refute FSharpTest.namespace_name?("_")
    refute FSharpTest.namespace_name?("__LINE__")
    refute FSharpTest.namespace_name?("global")
    refute FSharpTest.namespace_name?("1bad")
    refute FSharpTest.namespace_name?(".Acme")
    refute FSharpTest.namespace_name?("Acme.")
    refute FSharpTest.namespace_name?("Acme..Billing")
    refute FSharpTest.namespace_name?("Acme-Billing")
    refute FSharpTest.namespace_name?("``unclosed")
    refute FSharpTest.namespace_name?(nil)
    refute FSharpTest.namespace_name?(:Acme)

    assert FSharpTest.module_name("rounding.muro") == "roundingTests"
    assert FSharpTest.module_name("rounding.muro", nil) == "roundingTests"
    assert FSharpTest.module_name("rounding.muro", "Acme.Billing") == "Acme.Billing.roundingTests"

    {dir, path} = book("rounding.muro", @book)

    assert {:ok, %{source: default_src}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro")

    assert {:ok, %{source: nil_src}} =
             Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro", namespace: nil)

    assert default_src == nil_src
    assert default_src =~ "\n\nmodule roundingTests\n\nlet MURO_BOOK = "

    assert {:ok, %{source: ns_src, tests: 15, skips: [_]}} =
             Muro.emit_fsharp_test(path,
               root: dir,
               book: "rounding.muro",
               namespace: "Acme.Billing"
             )

    assert ns_src =~ "\n\nmodule Acme.Billing.roundingTests\n\nlet MURO_BOOK = "
    refute ns_src =~ "\n\nmodule roundingTests\n"

    assert {:ok, cli_out, cli_err} =
             Muro.CLI.Emit.run([
               path,
               "--backend",
               "fsharp-test",
               "--namespace",
               "Acme.Billing"
             ])

    assert cli_out =~ "\n\nmodule Acme.Billing.roundingTests\n\nlet MURO_BOOK = "
    refute String.ends_with?(cli_out, "\n\n")
    assert cli_err =~ "15 tests, 1 skipped\n"

    for bad <- ["", "class", "let", "params", "_", "__LINE__", "1bad", "Acme."] do
      assert {:error, msg} =
               Muro.emit_fsharp_test(path, root: dir, book: "rounding.muro", namespace: bad)

      assert msg =~ "namespace must be an F# namespace name"

      assert {:raise, "", cli_msg} =
               Muro.CLI.Emit.run([path, "--backend", "fsharp-test", "--namespace", bad])

      assert cli_msg =~ "--namespace must be an F# namespace name"
    end
  end

  test "muro gen and muro gen --check honor namespace in muro.toml and muro.exs for fsharp-test" do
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
    backend = "fsharp-test"

    [[modules]]
    book = "muro/a/list.muro"
    target = "tests/CoreListTests.fs"
    namespace = "Acme.Core"

    [[modules]]
    book = "muro/b/list.muro"
    target = "tests/CshrlListTests.fs"
    namespace = "Acme.Cshrl"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert {:ok, lines} = Muro.Gen.generate(manifest, dir, version)
    assert "written tests/CoreListTests.fs" in lines
    assert "written tests/CshrlListTests.fs" in lines
    assert :ok == Muro.Gen.check(manifest, dir, version)

    core = File.read!(Path.join(dir, "tests/CoreListTests.fs"))
    cshrl = File.read!(Path.join(dir, "tests/CshrlListTests.fs"))
    assert {:ok, core_hdr} = Muro.Gen.parse_header(core)
    assert {:ok, cshrl_hdr} = Muro.Gen.parse_header(cshrl)
    assert core_hdr.body =~ "\n\nmodule Acme.Core.listTests\n\nlet MURO_BOOK = "
    assert cshrl_hdr.body =~ "\n\nmodule Acme.Cshrl.listTests\n\nlet MURO_BOOK = "

    # Changing namespace in manifest causes --check to report drift.
    File.write!(
      Path.join(dir, "muro.toml"),
      File.read!(Path.join(dir, "muro.toml")) |> String.replace("Acme.Cshrl", "Acme.Std")
    )

    assert {:ok, updated} = Muro.Manifest.load(dir)
    assert {:error, drift} = Muro.Gen.check(updated, dir, version)
    assert drift =~ "tests/CshrlListTests.fs: differs from what muro/b/list.muro emits"

    assert {:ok, _} = Muro.Gen.generate(updated, dir, version)
    assert :ok == Muro.Gen.check(updated, dir, version)

    # Hand-editing the module line is caught as a hand edit.
    File.write!(
      Path.join(dir, "tests/CoreListTests.fs"),
      String.replace(core, "module Acme.Core.listTests", "module Acme.Edited.listTests")
    )

    assert {:error, edited} = Muro.Gen.check(updated, dir, version)
    assert edited =~ "tests/CoreListTests.fs: hand-edited target"

    # Also verify muro.exs manifest entries with namespace:.
    exs_dir = tmp_dir()
    write_book(exs_dir, "priv/muro/list.muro", book_src)

    File.write!(Path.join(exs_dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
        {"priv/muro/list.muro", "test/ListTests.fs",
         [kind: :fsharp_test, namespace: "Acme.Exs"]}
      ]
    ]
    """)

    assert {:ok, exs_manifest} = Muro.Manifest.load(exs_dir)

    assert {:ok, ["written test/ListTests.fs"]} =
             Muro.Gen.generate(exs_manifest, exs_dir, version)

    assert :ok == Muro.Gen.check(exs_manifest, exs_dir, version)
    assert File.read!(Path.join(exs_dir, "test/ListTests.fs")) =~ "module Acme.Exs.listTests\n\n"
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "same-stem F# books with distinct --namespace values build and pass in one xUnit project" do
    dir = tmp_dir()

    assert {:ok, %{source: list_core, tests: t1}} =
             Muro.emit_fsharp_test("examples/list.muro", namespace: "Acme.Core")

    assert {:ok, %{source: list_cshrl, tests: t2}} =
             Muro.emit_fsharp_test("examples/cshrl/std/list.muro", namespace: "Acme.Cshrl")

    assert {:ok, %{source: tree_core, tests: t3}} =
             Muro.emit_fsharp_test("examples/tree.muro", namespace: "Acme.Core")

    assert {:ok, %{source: tree_rust, tests: t4}} =
             Muro.emit_fsharp_test("examples/lower-rust/tree.muro", namespace: "Acme.``class``")

    # Also cover hyphen-vs-underscore stem fold collision (word-kind.muro vs word_kind.muro).
    wk_src = """
    def ok : run Nat := suc 0
    def ok-eq : evidence {ok ≡ suc 0 : Nat} := refl
    """

    wk_hyphen = write_book(dir, "a/word-kind.muro", wk_src)
    wk_under = write_book(dir, "b/word_kind.muro", wk_src)

    assert {:ok, %{source: wk1, tests: t5}} =
             Muro.emit_fsharp_test(wk_hyphen, root: dir, namespace: "Acme.Hyphen")

    assert {:ok, %{source: wk2, tests: t6}} =
             Muro.emit_fsharp_test(wk_under, root: dir, namespace: "Acme.Under")

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-lang",
        "F#",
        "-n",
        "SameStemFs",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    tests_fs = Path.join(proj, "Tests.fs")
    if File.regular?(tests_fs), do: File.rm!(tests_fs)

    files = [
      {"CoreListTests.fs", list_core},
      {"CshrlListTests.fs", list_cshrl},
      {"CoreTreeTests.fs", tree_core},
      {"LowerRustTreeTests.fs", tree_rust},
      {"HyphenWordKindTests.fs", wk1},
      {"UnderWordKindTests.fs", wk2}
    ]

    for {name, src} <- files do
      File.write!(Path.join(proj, name), src)
    end

    fsproj = Path.join(proj, "SameStemFs.fsproj")

    compile =
      files
      |> Enum.map_join("\n", fn {name, _} -> "    <Compile Include=\"#{name}\" />" end)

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

    total = t1 + t2 + t3 + t4 + t5 + t6
    assert total > 0

    {test_out, test_code} = dotnet(["test", proj, "--no-build", "--nologo"])
    assert test_code == 0, test_out
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+#{total},/
  end

  @tag skip: @dotnet_skip
  @tag timeout: 180_000
  test "--impl interops with idiomatic curried F# host modules for DUs, recursive data, Opt, Bytes, Unit, Atom, and primitives" do
    dir = tmp_dir()

    pricing_path =
      write_book(dir, "pricing.muro", """
      data Tier : Type where
        Free : Tier
        Paid : U64 → Tier

      data Point : Type where
        Mk : U64 → U64 → Point

      data Color : Type where
        red : Color
        box : Nat → Color

      data List (A : Type) : Type where
        nil : List A
        cons : A → List A → List A

      data Tree (A : Type) : Type where
        Leaf : A → Tree A
        Node : Tree A → Tree A → Tree A

      data ExtTier : Type where
        EFree : ExtTier
        EPaid : U64 → ExtTier

      def add-u64 : run Π (a : U64) → Π (b : U64) → U64 :=
        λ (a : U64) → λ (b : U64) → addi a b
      def is-zero : run Π (a : U64) → WBool :=
        λ (a : U64) → eqi a (toU64 0)
      def tier-of : run Π (n : U64) → Tier :=
        λ (n : U64) → Paid n
      def free-tier : run Tier := Free
      def mk-point : run Π (x : U64) → Π (y : U64) → Point :=
        λ (x : U64) → λ (y : U64) → Mk x y
      def color-red : run Color := red
      def color-box : run Π (n : Nat) → Color := λ (n : Nat) → box n
      def nums : run List Nat := cons (suc 0) (cons (suc (suc 0)) nil)
      def empty-nums : run List Nat := nil
      def sample-tree : run Tree U64 := Node (Leaf (toU64 1)) (Leaf (toU64 2))
      def ext-tier : run Π (n : U64) → ExtTier := λ (n : U64) → EPaid n
      def unit-val : run Unit := tt
      def take-unit : run Π (u : Unit) → Π (x : U64) → U64 :=
        λ (_ : Unit) → λ (x : U64) → x
      def opt-none : run Opt U8 := wnone
      def opt-some : run Π (x : U8) → Opt U8 := λ (x : U8) → wsome x
      def opt-nested-none : run Opt (Opt U8) := wsome wnone
      def opt-nested-some : run Opt (Opt U8) := wsome (wsome (toU8 9))
      def raw-bytes : run Bytes := b"ab"
      def empty-bytes : run Bytes := b""
      def pair-bytes : run Bytes × Bytes := (b"ab", b"cd")
      def echo-bytes : run Π (b : Bytes) → Bytes := λ (b : Bytes) → b
      def atom-tag : run Atom := :gold-tier
      def echo-atom : run Π (a : Atom) → Atom := λ (a : Atom) → a
      def neg-sub : run Π (a : I64) → Π (b : I64) → I64 :=
        λ (a : I64) → λ (b : I64) → subi a b
      def say-hi : run String := "hello"

      def add-ok : evidence {add-u64 (toU64 2) (toU64 3) ≡ toU64 5 : U64} := refl
      def zero-ok : evidence {is-zero (toU64 0) ≡ wtrue : WBool} := refl
      def nonzero-ok : evidence {is-zero (toU64 7) ≡ wfalse : WBool} := refl
      def tier-ok : evidence {tier-of (toU64 5) ≡ Paid (toU64 5) : Tier} := refl
      def free-ok : evidence {free-tier ≡ Free : Tier} := refl
      def point-ok : evidence {mk-point (toU64 3) (toU64 4) ≡ Mk (toU64 3) (toU64 4) : Point} := refl
      def red-ok : evidence {color-red ≡ red : Color} := refl
      def box-ok : evidence {color-box (suc (suc 0)) ≡ box (suc (suc 0)) : Color} := refl
      def nums-ok : evidence {nums ≡ cons (suc 0) (cons (suc (suc 0)) nil) : List Nat} := refl
      def empty-nums-ok : evidence {empty-nums ≡ nil : List Nat} := refl
      def tree-ok : evidence {sample-tree ≡ Node (Leaf (toU64 1)) (Leaf (toU64 2)) : Tree U64} := refl
      def ext-ok : evidence {ext-tier (toU64 9) ≡ EPaid (toU64 9) : ExtTier} := refl
      def unit-ok : evidence {unit-val ≡ tt : Unit} := refl
      def take-unit-ok : evidence {take-unit tt (toU64 42) ≡ toU64 42 : U64} := refl
      def opt-none-ok : evidence {opt-none ≡ wnone : Opt U8} := refl
      def opt-some-ok : evidence {opt-some (toU8 5) ≡ wsome (toU8 5) : Opt U8} := refl
      def opt-nested-none-ok : evidence {opt-nested-none ≡ wsome wnone : Opt (Opt U8)} := refl
      def opt-nested-some-ok : evidence {opt-nested-some ≡ wsome (wsome (toU8 9)) : Opt (Opt U8)} := refl
      def raw-ok : evidence {raw-bytes ≡ b"ab" : Bytes} := refl
      def empty-bytes-ok : evidence {empty-bytes ≡ b"" : Bytes} := refl
      def pair-bytes-ok : evidence {pair-bytes ≡ (b"ab", b"cd") : Bytes × Bytes} := refl
      def echo-bytes-ok : evidence {echo-bytes b"xy" ≡ b"xy" : Bytes} := refl
      def atom-ok : evidence {atom-tag ≡ :gold-tier : Atom} := refl
      def echo-atom-ok : evidence {echo-atom :silver ≡ :silver : Atom} := refl
      def neg-ok : evidence {neg-sub (toI64 0) (toI64 1) ≡ subi (toI64 0) (toI64 1) : I64} := refl
      def say-ok : evidence {say-hi ≡ "hello" : String} := refl
      def None : evidence {opt-none ≡ wnone : Opt U8} := refl
      def Some : evidence {opt-some (toU8 1) ≡ wsome (toU8 1) : Opt U8} := refl
      def Option : evidence {opt-none ≡ wnone : Opt U8} := refl
      """)

    assert {:ok, %{source: pricing_src, tests: 29, skips: []}} =
             Muro.emit_fsharp_test(pricing_path,
               root: dir,
               book: "pricing.muro",
               impl: "MyApp.Pricing"
             )

    assert pricing_src =~ "global.MyApp.Pricing.add_u64 2UL 3UL"
    assert pricing_src =~ "global.MyApp.Pricing.is_zero 0UL"
    assert pricing_src =~ "global.MyApp.Pricing.Tier.Paid(5UL)"
    assert pricing_src =~ "global.MyApp.Pricing.Tier.Free"
    assert pricing_src =~ "global.MyApp.Pricing.Color.red"
    assert pricing_src =~ "global.MyApp.Pricing.List.cons"
    assert pricing_src =~ "global.MyApp.Pricing.Tree.Node"
    assert pricing_src =~ "global.MyApp.Pricing.take_unit () 42UL"
    assert pricing_src =~ "global.Xunit.Assert.Equal(None, global.MyApp.Pricing.opt_none ())"
    assert pricing_src =~ "global.Xunit.Assert.Equal<byte[]>("
    assert pricing_src =~ "let None_2 () ="
    assert pricing_src =~ "let Some_2 () ="
    assert pricing_src =~ "let Option_2 () ="
    refute pricing_src =~ "type Tier"
    refute pricing_src =~ "type Color"

    proj = Path.join(dir, "proj")

    {new_out, new_code} =
      dotnet([
        "new",
        "xunit",
        "-lang",
        "F#",
        "-n",
        "PricingInterop",
        "--framework",
        Muro.Test.Dotnet.target_framework(),
        "-o",
        proj
      ])

    assert new_code == 0, new_out
    template = Path.join(proj, "Tests.fs")
    if File.regular?(template), do: File.rm!(template)

    File.write!(Path.join(proj, "Domain.fs"), """
    namespace Domain

    type ExtTier =
        | EFree
        | EPaid of uint64

    module ProdLists =
        // Production code using F#'s built-in list type, adapted by Host.fs.
        let sampleNumbers () : bigint list = [ 1I; 2I ]
    """)

    File.write!(Path.join(proj, "Host.fs"), """
    namespace MyApp

    module Pricing =
        type Tier =
            | Free
            | Paid of uint64

        type Point = Mk of uint64 * uint64

        [<RequireQualifiedAccess>]
        type Color =
            | red
            | box of bigint

        [<RequireQualifiedAccess>]
        type List<'A> =
            | nil
            | cons of 'A * List<'A>

        let rec private ofFsList (xs: 'A list) : List<'A> =
            match xs with
            | [] -> List.nil
            | h :: t -> List.cons (h, ofFsList t)

        type Tree<'A> =
            | Leaf of 'A
            | Node of Tree<'A> * Tree<'A>

        type ExtTier = Domain.ExtTier

        let add_u64 (a: uint64) (b: uint64) : uint64 = a + b
        let is_zero (a: uint64) : bool = a = 0UL
        let tier_of (n: uint64) : Tier = Paid n
        let free_tier () : Tier = Free
        let mk_point (x: uint64) (y: uint64) : Point = Mk(x, y)
        let color_red () : Color = Color.red
        let color_box (n: bigint) : Color = Color.box n
        let nums () : List<bigint> = ofFsList (Domain.ProdLists.sampleNumbers ())
        let empty_nums () : List<bigint> = ofFsList []
        let sample_tree () : Tree<uint64> = Node(Leaf 1UL, Leaf 2UL)
        let ext_tier (n: uint64) : ExtTier = ExtTier.EPaid n
        let unit_val () : unit = ()
        let take_unit () (x: uint64) : uint64 = x
        let opt_none () : byte option = None
        let opt_some (x: byte) : byte option = Some x
        let opt_nested_none () : byte option option = Some None
        let opt_nested_some () : byte option option = Some(Some 9uy)
        let raw_bytes () : byte[] = [| 0x61uy; 0x62uy |]
        let empty_bytes () : byte[] = Array.empty<byte>
        let pair_bytes () : byte[] * byte[] = ([| 0x61uy; 0x62uy |], [| 0x63uy; 0x64uy |])
        let echo_bytes (b: byte[]) : byte[] = b
        let atom_tag () : string = "gold-tier"
        let echo_atom (a: string) : string = a
        let neg_sub (a: int64) (b: int64) : int64 = a - b
        let say_hi () : string = "hello"
    """)

    File.write!(Path.join(proj, "PricingTests.fs"), pricing_src)

    fsproj = Path.join(proj, "PricingInterop.fsproj")

    compile =
      ["Domain.fs", "Host.fs", "PricingTests.fs"]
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
    assert test_out =~ ~r/Failed:\s+0,\s+Passed:\s+29,\s+Skipped:\s+0/

    # Confirm a wrong byte[] payload fails Assert.Equal<byte[]> structurally.
    host_path = Path.join(proj, "Host.fs")

    File.write!(
      host_path,
      host_path
      |> File.read!()
      |> String.replace("[| 0x61uy; 0x62uy |]", "[| 0x61uy; 0x63uy |]", global: false)
    )

    {_rb, rb_code} = dotnet(["build", proj, "-warnaserror", "--nologo"])
    assert rb_code == 0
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
