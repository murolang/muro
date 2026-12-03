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

    # a parameter, an underflow, an overflow, and a left shift stay masked
    for name <- ["ident", "under", "bump", "wide", "shifted", "negated"] do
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
    assert call(ProbeWraps, :bump, [@max]) == 0
    assert call(ProbeWraps, :bump, [0]) == 1
    assert call(ProbeWraps, :bump, [-1]) == 0

    # in-range operands whose product leaves the range
    assert call(ProbeWraps, :wide, []) == rem(4_294_967_296 * 4_294_967_296 + 7, @max + 1)

    # large shifts: past the width the answer is 0, below it the mask applies
    assert call(ProbeWraps, :shifted, [1, 63]) == 1 <<< 63
    assert call(ProbeWraps, :shifted, [3, 63]) == 1 <<< 63
    assert call(ProbeWraps, :shifted, [1, 64]) == 0
    assert call(ProbeWraps, :shifted, [1, 200]) == 0
    assert call(ProbeWraps, :shifted, [@max, 1]) == @max - 1

    assert call(ProbeWraps, :negated, [0]) == @max
    assert call(ProbeWraps, :negated, [@max]) == 0
    assert call(ProbeWraps, :negated, [-1]) == 0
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
    for name <- ["muro_hot_pat_0", "muro_hot_pat_12", "muro_fold_0", "muro_fold_7", "muro_cls_3"] do
      assert Muro.Emit.Helpers.class_span?(name), name
    end

    for name <- ["muro_hot_pat", "muro_fold", "muro_fold_x", "my_fold_0"] do
      refute Muro.Emit.Helpers.class_span?(name), name
    end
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

    def bump : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi x (toU64 1)

    def wide : run U64 :=
      addi (muli (toU64 4294967296) (toU64 4294967296)) (toU64 7)

    def shifted : run Π (+ x : U64) → Π (n : Nat) → U64 :=
      λ (+ x : U64) → λ (n : Nat) → shli x n

    def negated : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → noti x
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
