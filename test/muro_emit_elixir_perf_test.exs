defmodule Muro.EmitElixirPerfTest do
  use ExUnit.Case, async: true

  import Bitwise

  @moduletag timeout: 120_000

  @max 18_446_744_073_709_551_615

  # ---- range-aware masks ----------------------------------------------

  test "a mask is dropped where the value is provably in range" do
    src = emit!("ranges", ranges_book(), ProbeRanges)

    # literal, byte payload, slice length, and in-range sums are not masked
    assert fun_src(src, "lit") =~ ~r/\A\(\) do\s+5\s+end|\A do\s+5\s+end/
    refute fun_src(src, "payload") =~ "muro_u64("
    refute fun_src(src, "payload") =~ "18_446_744_073_709_551_615"
    refute fun_src(src, "lenOf") =~ "muro_u64("
    refute fun_src(src, "lenOf") =~ "18_446_744_073_709_551_615"
    refute fun_src(src, "inRangeSum") =~ "muro_u64("
    refute fun_src(src, "inRangeSum") =~ "18_446_744_073_709_551_615"

    [{ProbeRanges, _}] = Code.compile_string(src)
    assert call(ProbeRanges, :lit, []) == 5
    assert call(ProbeRanges, :payload, ["abc", 1]) == 98
    assert call(ProbeRanges, :payload, ["abc", 3]) == 256
    assert call(ProbeRanges, :lenOf, ["hello"]) == 5
    assert call(ProbeRanges, :inRangeSum, []) == 300
  end

  test "wrap-around is kept where the value can leave the range" do
    src = emit!("wraps", wraps_book(), ProbeWraps)

    # closed constant underflow and overflow fold with exact U64 wrap-around
    assert fun_src(src, "under") =~ ~r/\A do\s+18446744073709551615\s+end/
    assert fun_src(src, "wide") =~ ~r/\A do\s+7\s+end/

    # a parameter, dynamic underflow/overflow, and a variable left shift stay masked
    for name <- ["ident", "underParam", "bump", "wideParam", "shifted", "negated", "bandBoth"] do
      body = fun_src(src, name)

      assert body =~ "muro_u64(" or body =~ "18_446_744_073_709_551_615" or
               body =~ "Muro.Word.",
             "#{name} lost its mask:\n#{body}"
    end

    [{ProbeWraps, _}] = Code.compile_string(src)

    # a host parameter is any integer: negative and past 2^64 both wrap
    assert call(ProbeWraps, :ident, [-1]) == @max
    assert call(ProbeWraps, :ident, [@max + 1]) == 0
    assert call(ProbeWraps, :ident, [@max]) == @max
    assert call(ProbeWraps, :ident, [0]) == 0
    assert call(ProbeWraps, :ident, [1 <<< 70]) == 0
    assert call(ProbeWraps, :ident, [-(1 <<< 70) - 3]) == @max - 2

    # 0 - 1 and 2^64 - 1 + 1
    assert call(ProbeWraps, :under, []) == @max
    assert call(ProbeWraps, :underParam, [0]) == @max
    assert call(ProbeWraps, :underParam, [5]) == 4
    assert call(ProbeWraps, :bump, [@max]) == 0
    assert call(ProbeWraps, :bump, [0]) == 1
    assert call(ProbeWraps, :bump, [-1]) == 0

    # in-range operands whose product leaves the range
    assert call(ProbeWraps, :wide, []) == rem(4_294_967_296 * 4_294_967_296 + 7, @max + 1)
    assert call(ProbeWraps, :wideParam, [4_294_967_296]) == 7

    # large shifts: past the width the answer is 0, below it the mask applies
    assert call(ProbeWraps, :shifted, [1, 63]) == 1 <<< 63
    assert call(ProbeWraps, :shifted, [3, 63]) == 1 <<< 63
    assert call(ProbeWraps, :shifted, [1, 64]) == 0
    assert call(ProbeWraps, :shifted, [1, 200]) == 0
    assert call(ProbeWraps, :shifted, [@max, 1]) == @max - 1

    assert call(ProbeWraps, :negated, [0]) == @max
    assert call(ProbeWraps, :negated, [@max]) == 0
    assert call(ProbeWraps, :negated, [-1]) == 0

    assert call(ProbeWraps, :bandBoth, [-1, -1]) == @max
    assert call(ProbeWraps, :bandBoth, [-(1 <<< 70) - 1, -(1 <<< 70) - 1]) == @max
  end

  test "emitted words agree with Muro.Word on a grid of edge values" do
    src = emit!("wraps", wraps_book(), ProbeWordsGrid)
    [{ProbeWordsGrid, _}] = Code.compile_string(src)

    edges = [0, 1, 2, 255, 256, 1 <<< 32, (1 <<< 59) - 1, 1 <<< 59, 1 <<< 63, @max - 1, @max]

    for x <- edges do
      assert call(ProbeWordsGrid, :ident, [x]) == Muro.Word.cast(:u64, x)
      assert call(ProbeWordsGrid, :bump, [x]) == Muro.Word.add(:u64, x, 1)
      assert call(ProbeWordsGrid, :negated, [x]) == Muro.Word.bnot(:u64, x)

      for n <- [0, 1, 31, 63, 64, 65, 1000] do
        assert call(ProbeWordsGrid, :shifted, [x, n]) == Muro.Word.shl(:u64, x, n)
      end
    end
  end

  # ---- byte folds --------------------------------------------------------

  test "a byte fold is a direct recursive helper, not a closure per byte" do
    src = emit!("folds", folds_book(), ProbeFolds)
    assert src =~ ~r/defp muro_fold_0\(/
    refute src =~ "recur = fn"
    refute src =~ "recur.("

    assert fun_src(src, "countBig") =~ "muro_fold_"
    [{ProbeFolds, _}] = Code.compile_string(src)

    for bin <- ["", "a", "abc", <<200, 201, 202>>, :binary.copy("x", 5000)] do
      assert call(ProbeFolds, :sumBytes, [bin]) == fold_oracle(bin)
      assert call(ProbeFolds, :sumBytes, [bin]) == call(ProbeFolds, :sumBytes, [bin])
    end

    # free variables are passed through the helper
    assert call(ProbeFolds, :addEach, ["abc", 10]) == 3 * 10
    assert call(ProbeFolds, :addEach, ["", 10]) == 0
  end

  test "a non-binary reaches the lifted fold as the same CaseClauseError" do
    src = emit!("folds", folds_book(), ProbeFoldsErr)
    [{ProbeFoldsErr, _}] = Code.compile_string(src)

    for bad <- [1, :atom, [1, 2], {:a}, 1.5, -1, <<1::3>>] do
      err = assert_raise CaseClauseError, fn -> call(ProbeFoldsErr, :sumBytes, [bad]) end
      assert err.term == bad
    end
  end

  # ---- compiled patterns --------------------------------------------------

  test "a hot scan reads its compiled pattern from a module helper" do
    src = emit!("hot", hot_book(), ProbeHot)
    assert src =~ ~r/defp muro_hot_pat_0 do/
    refute fun_src(src, "countLf") =~ "compile_pattern"
    assert fun_src(src, "countLf") =~ "muro_hot_pat_0()"

    # the pattern is compiled once, in the helper
    assert length(Regex.scan(~r/:binary\.compile_pattern/, src)) == 1

    [{ProbeHot, _}] = Code.compile_string(src)
    body = :binary.copy("a", 1000) <> "\n" <> :binary.copy("b", 1000) <> "\n\n"
    assert call(ProbeHot, :countLf, [body]) == 3
    assert call(ProbeHot, :countLf, [body]) == 3
    assert call(ProbeHot, :countLf, [""]) == 0
  end

  test "the module helpers are reserved against a run of the same name" do
    for name <- [
          "muro_hot_pat_0",
          "muro_hot_pat_12",
          "muro_needle_pat_0",
          "muro_needle_pat_4",
          "muro_fold_0",
          "muro_fold_7",
          "muro_cls_3"
        ] do
      assert Muro.Emit.Helpers.class_span?(name), name
    end

    assert "muro_init_pats" in Muro.Emit.Helpers.runs()
    assert "muro_needle_pat_0" in Muro.Emit.Helpers.runs()

    for name <- ["muro_hot_pat", "muro_needle_pat", "muro_fold", "muro_fold_x", "my_fold_0"] do
      refute Muro.Emit.Helpers.class_span?(name), name
    end
  end

  # ---- constant folding and precompiled patterns --------------------------

  test "constant unsigned word ops fold at emit time with exact width semantics" do
    src = emit!("const_fold", const_fold_book(), ProbeConstFold)

    # noti of bit 63 (literal, public def, and internal def) folds to 2^63 - 1
    for name <- ["notStopLit", "notStopPub", "notStopPriv", "notShiftStop", "xorStop"] do
      body = fun_src(src, name)
      assert body =~ ~r/\A do\s+9223372036854775807\s+end/, "#{name} did not fold:\n#{body}"
      refute body =~ "Bitwise.bxor"
    end

    # spanAll-style masking folds noti stop and omits muro_u64
    span_body = fun_src(src, "spanMask")
    assert span_body =~ "Bitwise.band(x0, 9223372036854775807)"
    refute span_body =~ "Bitwise.bxor"
    refute span_body =~ "muro_u64("

    # unused run internal constant folded away is omitted (no unused defp warning)
    refute src =~ "defp privStop"
    assert src =~ "def pubStop do"

    # width-specific folds across U8, U32, U64
    assert fun_src(src, "u8Wrap") =~ ~r/\A do\s+255\s+end/
    assert fun_src(src, "u32Wrap") =~ ~r/\A do\s+4294967295\s+end/
    assert fun_src(src, "u64AndOr") =~ ~r/\A do\s+15\s+end/
    assert fun_src(src, "u64ShiftOut") =~ ~r/\A do\s+0\s+end/
    assert fun_src(src, "u8Cast") =~ ~r/\A do\s+1\s+end/
    assert fun_src(src, "u64DivZero") =~ ~r/\A do\s+:none\s+end/
    assert fun_src(src, "u64DivOk") =~ ~r/\A do\s+\{:some, 5\}\s+end/
    assert fun_src(src, "u64LtTrue") =~ ~r/\A do\s+true\s+end/

    # compiles cleanly under elixirc --warnings-as-errors
    assert_elixirc_clean!(src)

    [{ProbeConstFold, _}] = Code.compile_string(src)
    mask63 = (1 <<< 63) - 1
    assert call(ProbeConstFold, :notStopLit, []) == mask63
    assert call(ProbeConstFold, :notStopPub, []) == mask63
    assert call(ProbeConstFold, :notStopPriv, []) == mask63
    assert call(ProbeConstFold, :notShiftStop, []) == mask63
    assert call(ProbeConstFold, :xorStop, []) == mask63
    assert call(ProbeConstFold, :u8Wrap, []) == 255
    assert call(ProbeConstFold, :u32Wrap, []) == 4_294_967_295
    assert call(ProbeConstFold, :u64AndOr, []) == 15
    assert call(ProbeConstFold, :u64ShiftOut, []) == 0
    assert call(ProbeConstFold, :u8Cast, []) == 1
    assert call(ProbeConstFold, :u64DivZero, []) == :none
    assert call(ProbeConstFold, :u64DivOk, []) == {:some, 5}
    assert call(ProbeConstFold, :u64LtTrue, []) == true

    # behavioral equivalence of spanMask across negative, boundary, and > 2^64 inputs
    edges = [
      -(1 <<< 70) - 3,
      -1,
      0,
      1,
      7,
      1 <<< 59,
      (1 <<< 63) - 1,
      1 <<< 63,
      (1 <<< 63) + 42,
      @max,
      @max + 1,
      (1 <<< 70) + 9
    ]

    for x <- edges do
      assert call(ProbeConstFold, :spanMask, [x]) == Muro.Word.band(:u64, x, mask63)
      assert call(ProbeConstFold, :low3, [x]) == Muro.Word.band(:u64, x, 7)

      assert call(ProbeConstFold, :shr3Plus1, [x]) ==
               Muro.Word.add(:u64, Muro.Word.shr(:u64, x, 3), 1)
    end
  end

  test "reduced bignum masks on band, shifts, lifted folds, and FoldFast callers" do
    src = emit!("masks", masks_book(), ProbeMasks)

    # band with known in-range right operand drops muro_u64 on left operand
    refute fun_src(src, "low3") =~ "muro_u64("
    # shri by constant 3 + 1 fits in U64 without an outer muro_u64
    shr_body = fun_src(src, "shr3Plus1")
    assert shr_body =~ "Bitwise.bsr("
    refute shr_body =~ "Muro.Word.shr"
    assert length(Regex.scan(~r/muro_u64\(/, shr_body)) == 1

    # lifted fold with constant z and xor step drops muro_u64 completely
    refute fun_src(src, "xorBytes") =~ "muro_u64("
    refute fun_src(src, "xorBytesPlus1") =~ "muro_u64("
    assert src =~ ~r/defp muro_fold_0\([^)]*\)/
    refute Regex.run(~r/defp muro_fold_0\(.*?\n  end/s, src) |> hd() =~ "muro_u64("

    # FoldFast class caller drops muro_u64 and bxor
    span_all = fun_src(src, "spanAll")
    refute span_all =~ "muro_u64("
    refute span_all =~ "Bitwise.bxor"
    assert span_all =~ "9223372036854775807"

    # needle scan uses precompiled pattern and drops all 0xFFFFFFFFFFFFFFFF masks
    crlf = fun_src(src, "crlfFold")
    assert crlf =~ ":binary.match(muro__s, muro_needle_pat_0())"
    refute crlf =~ "0xFFFFFFFFFFFFFFFF"
    assert fun_src(src, "crlfClone") =~ "muro_needle_pat_0()"
    # identical needle patterns are deduplicated into one compile_pattern call
    assert length(Regex.scan(~r/:binary\.compile_pattern\(<<13, 10, 13, 10>>\)/, src)) == 1
    # single @on_load initializes both class and needle patterns
    assert length(Regex.scan(~r/@on_load :muro_init_pats/, src)) == 1
    refute src =~ ":muro_miss"

    # compiles to .beam with --warnings-as-errors and runs cleanly in a fresh VM
    assert_elixirc_beam_runs!(
      src,
      ProbeMasks,
      "IO.inspect({ProbeMasks.spanAll(\"abc\"), ProbeMasks.spanAll(\"ab\\nc\"), ProbeMasks.crlfFold(\"GET / HTTP/1.1\\r\\n\\r\\n\"), ProbeMasks.xorBytes(<<1, 2, 4>>)})"
    )

    [{ProbeMasks, _}] = Code.compile_string(src)
    assert call(ProbeMasks, :spanAll, ["abc"]) == 3
    assert call(ProbeMasks, :spanAll, ["ab\nc"]) == 2

    assert call(ProbeMasks, :crlfFold, ["GET / HTTP/1.1\r\n\r\n"]) ==
             Bitwise.bor(4, Bitwise.bsl(18, 3))

    assert call(ProbeMasks, :crlfClone, ["GET / HTTP/1.1\r\n\r\n"]) ==
             Bitwise.bor(4, Bitwise.bsl(18, 3))

    assert call(ProbeMasks, :xorBytes, [<<1, 2, 4>>]) == 7
    assert call(ProbeMasks, :xorBytesPlus1, [<<1, 2, 4>>]) == 8
  end

  test "reloading a module with @on_load updates cached binary patterns" do
    src1 = emit!("reload1", single_class_book(10), ProbeReloadPat)
    [{ProbeReloadPat, _}] = Code.compile_string(src1)
    assert call(ProbeReloadPat, :scan, ["ab\nc"]) == Bitwise.bor(2, 1 <<< 63)
    assert call(ProbeReloadPat, :scan, ["ab:c"]) == 4

    :code.purge(ProbeReloadPat)
    :code.delete(ProbeReloadPat)

    src2 = emit!("reload2", single_class_book(58), ProbeReloadPat)
    [{ProbeReloadPat, _}] = Code.compile_string(src2)
    assert call(ProbeReloadPat, :scan, ["ab:c"]) == Bitwise.bor(2, 1 <<< 63)
    assert call(ProbeReloadPat, :scan, ["ab\nc"]) == 4
  end

  test "runs named muro_init_pats and muro_needle_pat_0 take _2 alongside needle scans" do
    book =
      masks_book() <>
        """

        def muro_init_pats : run U64 := toU64 11
        def muro_needle_pat_0 : run U64 := toU64 22
        """

    src = emit!("clash_pat", book, ProbeClashPat)
    assert src =~ "def muro_init_pats_2 do"
    assert src =~ "def muro_needle_pat_0_2 do"
    assert_elixirc_clean!(src)
    [{ProbeClashPat, _}] = Code.compile_string(src)
    assert call(ProbeClashPat, :muro_init_pats_2, []) == 11
    assert call(ProbeClashPat, :muro_needle_pat_0_2, []) == 22
    assert call(ProbeClashPat, :crlfFold, ["a\r\n\r\nb"]) == Bitwise.bor(4, Bitwise.bsl(5, 3))
  end

  test "a run named like a helper takes the _2 form and the module compiles" do
    book = """
    def muro_fold_0 : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → addi a (asU64 b)) s
    """

    src = emit!("clash", book, ProbeClash)
    assert src =~ "def muro_fold_0_2("
    [{ProbeClash, _}] = Code.compile_string(src)
    assert call(ProbeClash, :muro_fold_0_2, ["ab"]) == 97 + 98
  end

  test "closed remi, checked addc subc mulc, and a closed I64 op fold as emitted" do
    src = emit!("checked_fold", const_fold_book(), ProbeCheckedFold)

    assert fun_src(src, "u64RemZero") =~ ~r/\A do\s+:none\s+end/
    assert fun_src(src, "u64RemOk") =~ ~r/\A do\s+\{:some, 1\}\s+end/
    assert fun_src(src, "u64AddcOk") =~ ~r/\A do\s+\{:some, 5\}\s+end/
    assert fun_src(src, "u64AddcOver") =~ ~r/\A do\s+:none\s+end/
    assert fun_src(src, "u8AddcOver") =~ ~r/\A do\s+:none\s+end/
    assert fun_src(src, "u64SubcOk") =~ ~r/\A do\s+\{:some, 3\}\s+end/
    assert fun_src(src, "u64SubcUnder") =~ ~r/\A do\s+:none\s+end/
    assert fun_src(src, "u64MulcOk") =~ ~r/\A do\s+\{:some, 42\}\s+end/
    assert fun_src(src, "u64MulcOver") =~ ~r/\A do\s+:none\s+end/

    for name <- [
          "u64RemZero",
          "u64RemOk",
          "u64AddcOk",
          "u64AddcOver",
          "u64SubcUnder",
          "u64MulcOver"
        ] do
      refute fun_src(src, name) =~ "Muro.Word.",
             "#{name} stayed a Muro.Word call:\n#{fun_src(src, name)}"
    end

    add_body = fun_src(src, "i64Add")
    assert add_body =~ "Muro.Word.add(:i64,"
    refute add_body =~ ~r/\A do\s+\d+\s+end/

    not_body = fun_src(src, "i64Not")
    assert not_body =~ "Muro.Word.bnot(:i64,"
    refute not_body =~ ~r/\A do\s+\d+\s+end/

    [{ProbeCheckedFold, _}] = Code.compile_string(src)
    assert call(ProbeCheckedFold, :u64RemZero, []) == :none
    assert call(ProbeCheckedFold, :u64RemOk, []) == {:some, 1}
    assert call(ProbeCheckedFold, :u64AddcOk, []) == {:some, 5}
    assert call(ProbeCheckedFold, :u64AddcOver, []) == :none
    assert call(ProbeCheckedFold, :u8AddcOver, []) == :none
    assert call(ProbeCheckedFold, :u64SubcOk, []) == {:some, 3}
    assert call(ProbeCheckedFold, :u64SubcUnder, []) == :none
    assert call(ProbeCheckedFold, :u64MulcOk, []) == {:some, 42}
    assert call(ProbeCheckedFold, :u64MulcOver, []) == :none
    assert call(ProbeCheckedFold, :i64Add, []) == Muro.Word.add(:i64, 1, 2)
    assert call(ProbeCheckedFold, :i64Not, []) == Muro.Word.bnot(:i64, 0)
  end

  test "the elixir outline of a FoldFast book and a folded internal matches the module" do
    assert_outline_matches!(hot_book(), :hot)
    assert_outline_matches!(masks_book(), :class)
    assert_outline_matches!(const_fold_book(), :folded)
  end

  # ---- inlining ------------------------------------------------------------

  test "small non-recursive runs are inlined and recursive ones are not" do
    src = emit!("ranges", ranges_book(), ProbeInline)
    assert src =~ "@compile {:inline,"
    [attr] = Regex.run(~r/@compile \{:inline,.*?\]\}/s, src)
    assert attr =~ "lit: 0"
    # a run no other run calls gains nothing from it
    refute attr =~ "useLit"
    [{ProbeInline, _}] = Code.compile_string(src)
    assert call(ProbeInline, :lit, []) == 5

    rec = emit!("rec", rec_book(), ProbeRec)
    refute rec =~ "@compile {:inline"
    [{ProbeRec, _}] = Code.compile_string(rec)
    assert call(ProbeRec, :loop, [{:link, {:link, :stop}}]) == 0
  end

  # ---- helpers --------------------------------------------------------------

  defp emit!(stem, book, mod) do
    dir = Path.join(System.tmp_dir!(), "muro-elixir-perf-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, stem <> ".muro")
    File.write!(path, book)

    case Muro.emit_file(path, mod) do
      {:ok, src} -> src
      other -> flunk("emit failed: #{inspect(other)}")
    end
  end

  defp fun_src(src, name) do
    src
    |> String.split(~r/\n  defp? #{name}/, parts: 2)
    |> Enum.at(1)
    |> String.split(~r/\n  (defp?|@) /)
    |> hd()
  end

  defp call(mod, fun, args), do: apply(mod, fun, args)

  # Every outline clause is a clause of the emitted module, and every
  # emitted run is listed. A hot, needle, or class scan must outline,
  # and a folded-away internal must be absent from both.
  defp assert_outline_matches!(book_src, kind) do
    dir = Path.join(System.tmp_dir!(), "muro-outline-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      path = Path.join(dir, "#{kind}.muro")
      File.write!(path, book_src)
      assert {:ok, user} = Muro.Load.file(path)
      book = Muro.Prelude.for_emit(user)
      assert {:ok, outline} = Muro.Emit.outline(:elixir, book, path)
      src = Muro.Emit.emit_module(Muro.Emit.elixir_module(path), book, path: path)

      heads =
        src
        |> String.split("\n")
        |> Enum.map(&String.trim/1)
        |> Enum.filter(&String.match?(&1, ~r/\Adefp? /))

      outline_heads = Enum.reject(outline.clauses, &String.starts_with?(&1, "defmodule "))

      assert outline_heads -- heads == [],
             "#{kind} outline clause is not in the module:\n#{inspect(outline_heads -- heads)}"

      for {_source, fun} <- Muro.Emit.elixir_names(book),
          head <- Enum.filter(heads, &def_head?(&1, fun)) do
        assert head in outline_heads, "#{kind} emitted #{head} and the outline omitted it"
      end

      case kind do
        :hot ->
          assert src =~ "defp muro_hot_pat_0"
          assert Enum.any?(outline_heads, &String.starts_with?(&1, "def countLf"))

        :class ->
          assert src =~ "defp muro_needle_pat_0"
          assert src =~ "defp muro_cls_pat_"
          assert src =~ "@on_load :muro_init_pats"
          assert Enum.any?(outline_heads, &String.starts_with?(&1, "def spanAll"))
          assert Enum.any?(outline_heads, &String.starts_with?(&1, "def crlfFold"))

        :folded ->
          refute src =~ "defp privStop"
          refute Enum.any?(outline.clauses, &String.contains?(&1, "privStop"))
          assert Enum.any?(outline_heads, &String.starts_with?(&1, "def notStopPriv"))
      end
    after
      File.rm_rf!(dir)
    end
  end

  defp def_head?(head, fun) do
    String.match?(head, ~r/\Adefp? #{Regex.escape(fun)}(?:\(|\s|\z)/)
  end

  defp fold_oracle(bin), do: bin |> :binary.bin_to_list() |> Enum.sum()

  defp ranges_book do
    """
    def lit : run U64 := toU64 5

    def useLit : run U64 := addi lit (toU64 1)

    def payload : run Π (+ s : Slice) → Π (+ i : U64) → U64 :=
      λ (+ s : Slice) → λ (+ i : U64) →
        match (sliceGet s i) motive (λ _ → U64)
          | wsome b => asU64 b
          | wnone => toU64 256

    def lenOf : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → sliceLen s

    def inRangeSum : run U64 := addi (toU64 100) (muli (toU64 20) (toU64 10))
    """
  end

  defp wraps_book do
    """
    def ident : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi x (toU64 0)

    def under : run U64 := subi (toU64 0) (toU64 1)

    def underParam : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → subi x (toU64 1)

    def bump : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi x (toU64 1)

    def wide : run U64 :=
      addi (muli (toU64 4294967296) (toU64 4294967296)) (toU64 7)

    def wideParam : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi (muli x (toU64 4294967296)) (toU64 7)

    def shifted : run Π (+ x : U64) → Π (n : Nat) → U64 :=
      λ (+ x : U64) → λ (n : Nat) → shli x n

    def negated : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → noti x

    def bandBoth : run Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ x : U64) → λ (+ y : U64) → andi x y
    """
  end

  defp assert_elixirc_clean!(src) do
    dir = Path.join(System.tmp_dir!(), "muro-elixirc-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      path = Path.join(dir, "mod.ex")
      File.write!(path, src)

      {out, status} =
        System.cmd("elixirc", ["--warnings-as-errors", "-o", dir, path], stderr_to_stdout: true)

      assert status == 0, "elixirc failed:\n#{out}\n\n#{src}"
    after
      File.rm_rf!(dir)
    end
  end

  defp assert_elixirc_beam_runs!(src, _mod, expr) do
    dir = Path.join(System.tmp_dir!(), "muro-beam-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      path = Path.join(dir, "mod.ex")
      File.write!(path, src)

      {out, status} =
        System.cmd("elixirc", ["--warnings-as-errors", "-o", dir, path], stderr_to_stdout: true)

      assert status == 0, "elixirc failed:\n#{out}\n\n#{src}"

      {out2, status2} = System.cmd("elixir", ["-pa", dir, "-e", expr], stderr_to_stdout: true)
      assert status2 == 0, "fresh VM failed:\n#{out2}"
      assert out2 =~ "{3, 2, 148, 7}"
    after
      File.rm_rf!(dir)
    end
  end

  defp const_fold_book do
    """
    def pubStop : run U64 := toU64 9223372036854775808

    def privStop : run internal U64 := toU64 9223372036854775808

    def notStopLit : run U64 := noti (toU64 9223372036854775808)

    def notStopPub : run U64 := noti pubStop

    def notStopPriv : run U64 := noti privStop

    def notShiftStop : run U64 := noti (shli (toU64 1) 63)

    def xorStop : run U64 := xori (toU64 9223372036854775808) (toU64 18446744073709551615)

    def spanMask : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → andi x (noti privStop)

    def low3 : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → andi x (toU64 7)

    def shr3Plus1 : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi (shri x 3) (toU64 1)

    def u8Wrap : run U8 := subi (toU8 0) (toU8 1)

    def u32Wrap : run U32 := subi (toU32 0) (toU32 1)

    def u64AndOr : run U64 := andi (ori (toU64 15) (toU64 240)) (toU64 15)

    def u64ShiftOut : run U64 := shli (toU64 1) 64

    def u8Cast : run U8 := asU8 (toU32 257)

    def u64DivZero : run Opt U64 := divi (toU64 10) (toU64 0)

    def u64DivOk : run Opt U64 := divi (toU64 10) (toU64 2)

    def u64LtTrue : run WBool := lti (toU64 1) (toU64 2)

    def u64RemZero : run Opt U64 := remi (toU64 10) (toU64 0)

    def u64RemOk : run Opt U64 := remi (toU64 10) (toU64 3)

    def u64AddcOk : run Opt U64 := addc (toU64 2) (toU64 3)

    def u64AddcOver : run Opt U64 := addc (toU64 18446744073709551615) (toU64 1)

    def u8AddcOver : run Opt U8 := addc (toU8 255) (toU8 1)

    def u64SubcOk : run Opt U64 := subc (toU64 5) (toU64 2)

    def u64SubcUnder : run Opt U64 := subc (toU64 1) (toU64 2)

    def u64MulcOk : run Opt U64 := mulc (toU64 6) (toU64 7)

    def u64MulcOver : run Opt U64 := mulc (toU64 4294967296) (toU64 4294967296)

    def i64Add : run I64 := addi (toI64 1) (toI64 2)

    def i64Not : run I64 := noti (toI64 0)
    """
  end

  defp masks_book do
    """
    import "std:bool.muro"

    def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
      λ (x : U8) → λ (y : U8) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def u64eq : run Π (x : U64) → Π (y : U64) → Bool :=
      λ (x : U64) → λ (y : U64) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def u64nil : run Π (x : U64) → Bool :=
      λ (x : U64) → u64eq x (toU64 0)

    def stopBit : run U64 := toU64 9223372036854775808

    def low3 : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → andi x (toU64 7)

    def shr3Plus1 : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi (shri x 3) (toU64 1)

    def xorBytes : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → xori a (asU64 b)) s

    def xorBytesPlus1 : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → addi (andi (xorBytes s) (toU64 255)) (toU64 1)

    def skipStep : run Π (b : U8) → Π (+ a : U64) → U64 :=
      λ (b : U8) → λ (+ a : U64) →
        match (u64nil (andi a stopBit)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 10)) motive (λ _ → U64)
                | true => ori a stopBit
                | false => addi a (toU64 1))
          | false => a

    def skipLine : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → skipStep b a) s

    def spanAll : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) → andi (skipLine s) (noti stopBit)

    def packEnd : run Π (st : U64) → Π (i : U64) → U64 :=
      λ (st : U64) → λ (i : U64) →
        ori (andi st (toU64 7)) (muli i (toU64 8))

    def endSt : run Π (a : U64) → U64 :=
      λ (a : U64) → andi a (toU64 7)

    def endIx : run Π (a : U64) → U64 :=
      λ (a : U64) →
        match (divi a (toU64 8)) motive (λ _ → U64)
          | wsome q => q
          | wnone => toU64 0

    def crlfByte : run Π (+ b : U8) → Π (+ a : U64) → U64 :=
      λ (+ b : U8) → λ (+ a : U64) →
        match (u64eq (endSt a) (toU64 4)) motive (λ _ → U64)
          | true => a
          | false =>
              (match (u8eq b (toU8 13)) motive (λ _ → U64)
                | true =>
                    (match (u64eq (endSt a) (toU64 2)) motive (λ _ → U64)
                      | true => packEnd (toU64 3) (addi (endIx a) (toU64 1))
                      | false => packEnd (toU64 1) (addi (endIx a) (toU64 1)))
                | false =>
                    (match (u8eq b (toU8 10)) motive (λ _ → U64)
                      | true =>
                          (match (u64eq (endSt a) (toU64 1)) motive (λ _ → U64)
                            | true => packEnd (toU64 2) (addi (endIx a) (toU64 1))
                            | false =>
                                (match (u64eq (endSt a) (toU64 3)) motive (λ _ → U64)
                                  | true => packEnd (toU64 4) (addi (endIx a) (toU64 1))
                                  | false => packEnd (toU64 0) (addi (endIx a) (toU64 1))))
                      | false => packEnd (toU64 0) (addi (endIx a) (toU64 1))))

    def crlfFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (packEnd (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → crlfByte b a)
          s

    def crlfClone : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (packEnd (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → crlfByte b a)
          s
    """
  end

  defp single_class_book(stop_byte) do
    """
    import "std:bool.muro"

    def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
      λ (x : U8) → λ (y : U8) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def u64nil : run Π (x : U64) → Bool :=
      λ (x : U64) →
        match (eqi x (toU64 0)) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def stopBit : run U64 := toU64 9223372036854775808

    def step : run Π (b : U8) → Π (+ a : U64) → U64 :=
      λ (b : U8) → λ (+ a : U64) →
        match (u64nil (andi a stopBit)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 #{stop_byte})) motive (λ _ → U64)
                | true => ori a stopBit
                | false => addi a (toU64 1))
          | false => a

    def scan : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → step b a) s
    """
  end

  defp folds_book do
    """
    def sumBytes : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → addi a (asU64 b)) s

    def countBig : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → addi a (asU64 b)) s

    def addEach : run Π (+ s : Slice) → Π (+ k : U64) → U64 :=
      λ (+ s : Slice) → λ (+ k : U64) →
        sliceFold U64 (toU64 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → addi a k) s
    """
  end

  defp hot_book do
    """
    import "std:bool.muro"

    def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
      λ (x : U8) → λ (y : U8) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def see : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
      λ (+ b : U8) → λ (+ n : U64) →
        match (u8eq b (toU8 10)) motive (λ _ → U64)
          | true => addi n (toU64 1)
          | false => n

    def countLf : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → see b n)
          s
    """
  end

  defp rec_book do
    """
    data Chain : Type where
      stop : Chain
      link : Π (rest : Chain) → Chain

    def loop : run Π (c : Chain) → U64 :=
      λ (c : Chain) →
        match c motive (λ _ → U64)
          | stop => toU64 0
          | link rest => loop rest
    """
  end
end
