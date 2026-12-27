defmodule Muro.BufTest do
  use ExUnit.Case, async: true

  alias Muro.{Check, Parser}
  alias Muro.IR.Check, as: IRCheck

  defp check_src(src) do
    with {:ok, book} <- Parser.parse(src) do
      Check.check_sig(Muro.Prelude.for_check(book))
    end
  end

  describe "is_data tightening across live constructor fields" do
    test "refuses + binder on a data type wrapping a Stream" do
      src = """
      data SBox : Type where
        sbox : Π (s : Stream Nat) → SBox

      def dupSBox : run Π (+ x : SBox) → SBox × SBox :=
        λ (+ x : SBox) → (x, x)
      """

      assert {:error, msg} = check_src(src)
      assert msg =~ "+ requires a copyable type"
    end

    test "refuses + binder on a data type wrapping a function" do
      src = """
      data FBox : Type where
        fbox : Π (f : Nat → Nat) → FBox

      def dupFBox : run Π (+ x : FBox) → FBox × FBox :=
        λ (+ x : FBox) → (x, x)
      """

      assert {:error, msg} = check_src(src)
      assert msg =~ "+ requires a copyable type"
    end

    test "allows + binder on a data type whose non-Data field is erased" do
      src = """
      data ErasedStream : Type where
        es : Π (-s : Stream Nat) → Π (+ n : Nat) → ErasedStream

      def dupES : run Π (+ x : ErasedStream) → ErasedStream × ErasedStream :=
        λ (+ x : ErasedStream) → (x, x)
      """

      assert :ok = check_src(src)
    end

    test "Muro.IR.Check refuses :reuse let capturing an affine Stream-wrapping data type" do
      {:ok, book} =
        Parser.parse("""
        data SBox : Type where
          sbox : Π (s : Stream Nat) → SBox
        """)

      bad = %{
        name: "dup",
        export: true,
        params: [{"b", {:data, "SBox"}, :affine}],
        ret: {:pair, {:data, "SBox"}, {:data, "SBox"}},
        body: {:let, "x", {:data, "SBox"}, :reuse, {:var, "b"}, {:pair, {:var, "x"}, {:var, "x"}}}
      }

      assert {:error, errors} = IRCheck.check([bad], book: book)
      assert Enum.any?(errors, &(&1 =~ "uses b as reusable"))
    end

    # `params: :open` already refused `+` on the abstract parameters
    # Feature and Carrier. `feat` stores a Feature, so PredProg is not
    # Data, and `+` on PredProg and on VersionSpace fails the same way.
    # examples/cshrl/envs/synth_bit.muro supplies both as data and still checks.
    @tag timeout: 120_000
    test "open params of synth.muro refuse + on PredProg" do
      assert {:error, msg} = Muro.Load.file("examples/cshrl/lib/synth.muro", params: :open)
      assert msg =~ "PredProg feat type: + requires a copyable type"
      assert msg =~ "VersionSpace vcons type: + requires a copyable type"
    end
  end

  describe "Buf surface syntax, typing, grades, reduction, and aliasing" do
    test "withBuf, bufLen, bufGet, bufSet, bufSwap check and reduce by refl on all four word kinds" do
      src = """
      def testU8 : run U8 :=
        withBuf U8 (toU64 3) (toU8 5) U8 (λ (b : Buf U8) →
          let (old, b1) = bufSwap b (toU64 1) (toU8 9) in
          let (cur, _b2) = bufGet b1 (toU64 1) in
          match old motive (λ _ → U8)
            | wsome o =>
                (match cur motive (λ _ → U8)
                  | wsome c => addi o c
                  | wnone => toU8 0)
            | wnone => toU8 0)

      def testU8-ok : evidence {testU8 ≡ toU8 14 : U8} := refl

      def testU32 : run U32 :=
        withBuf U32 (toU64 4) (toU32 10) U32 (λ (b : Buf U32) →
          let (n, b1) = bufLen b in
          let (o, _b2) = bufGet (bufSet (bufSet b1 (toU64 2) (toU32 42)) (toU64 9) (toU32 99)) (toU64 2) in
          match o motive (λ _ → U32)
            | wsome v => addi v (asU32 n)
            | wnone => toU32 0)

      def testU32-ok : evidence {testU32 ≡ toU32 46 : U32} := refl

      def testU64Oob : run U64 :=
        withBuf U64 (toU64 2) (toU64 7) U64 (λ (b : Buf U64) →
          let (o, _b1) = bufGet b (toU64 2) in
          match o motive (λ _ → U64)
            | wsome v => v
            | wnone => toU64 99)

      def testU64Oob-ok : evidence {testU64Oob ≡ toU64 99 : U64} := refl

      def testI64 : run I64 :=
        withBuf I64 (toU64 2) (toI64 1) I64 (λ (%1 b : Buf I64) →
          let (o, _b1) = bufGet (bufSet b (toU64 0) (subi (toI64 0) (toI64 3))) (toU64 0) in
          match o motive (λ _ → I64)
            | wsome v => v
            | wnone => toI64 0)

      def testI64-ok : evidence {testI64 ≡ subi (toI64 0) (toI64 3) : I64} := refl
      """

      assert :ok = check_src(src)
    end

    test "graded (1, 0) and ([0, 1], 0) binders work on Buf" do
      src = """
      def useLin : run Π (b : (1, 0) Buf U32) → U64 :=
        λ (b : (1, 0) Buf U32) →
          let (n, _b1) = bufLen b in
          n

      def useAff : run Π (b : ([0, 1], 0) Buf U32) → U64 :=
        λ (b : ([0, 1], 0) Buf U32) → toU64 0

      def callBoth : run U64 :=
        withBuf U32 (toU64 5) (toU32 0) U64 useLin

      def callBoth-ok : evidence {callBoth ≡ toU64 5 : U64} := refl
      """

      assert :ok = check_src(src)
    end

    test "refuses Buf in run or evidence term position" do
      src = """
      def bad : evidence Type := Buf U32
      """

      assert {:error, msg} = check_src(src)
      assert msg =~ "no promotion: Buf is an erased term"
    end

    test "refuses invalid Buf element types (F32, Nat, Slice, Buf)" do
      for elem <- ["F32", "Nat", "Slice", "(Buf U8)"] do
        src = """
        def bad : spec Type := Buf #{elem}
        """

        assert {:error, msg} = check_src(src)
        assert msg =~ "Buf element type must be U8, U32, U64, or I64"
      end
    end

    test "refuses + binder on Buf and on data/unboxed data wrapping Buf" do
      src1 = """
      def dupBuf : run Π (+ b : Buf U32) → U64 :=
        λ (+ b : Buf U32) → toU64 0
      """

      assert {:error, msg} = check_src(src1)
      assert msg =~ "+ requires a copyable type"

      src2 = """
      data Box : Type where
        box : Π (b : Buf U32) → Box

      def dupBox : run Π (+ x : Box) → Box × Box :=
        λ (+ x : Box) → (x, x)
      """

      assert {:error, msg} = check_src(src2)
      assert msg =~ "+ requires a copyable type"

      src3 = """
      unboxed data RowState : Type where
        rs : Π (+ j : U64) → Π (row : Buf U32) → RowState

      def dupRS : run Π (+ st : RowState) → RowState × RowState :=
        λ (+ st : RowState) → (st, st)
      """

      assert {:error, msg} = check_src(src3)
      assert msg =~ "+ requires a copyable type"
    end

    test "refuses using affine or linear Buf twice and leaving %1 Buf unused" do
      twice = """
      def bad : run U64 :=
        withBuf U32 (toU64 2) (toU32 0) U64 (λ (b : Buf U32) →
          let (n1, _b1) = bufLen b in
          let (n2, _b2) = bufLen b in
          addi n1 n2)
      """

      assert {:error, msg} = check_src(twice)
      assert msg =~ "affine variable used twice"

      unused_lin = """
      def bad : run U64 :=
        withBuf U32 (toU64 2) (toU32 0) U64 (λ (%1 _b : Buf U32) → toU64 0)
      """

      assert {:error, msg} = check_src(unused_lin)
      assert msg =~ "linear variable unused"
    end

    test "refuses withBuf whose result type is not Data (Buf, pair with Buf, wrapper, function)" do
      cases = [
        """
        def esc : run Buf U32 :=
          withBuf U32 (toU64 2) (toU32 0) (Buf U32) (λ (b : Buf U32) → b)
        """,
        """
        def esc : run U32 × Buf U32 :=
          withBuf U32 (toU64 2) (toU32 0) (U32 × Buf U32) (λ (b : Buf U32) → (toU32 1, b))
        """,
        """
        data Box : Type where
          box : Π (b : Buf U32) → Box

        def esc : run Box :=
          withBuf U32 (toU64 2) (toU32 0) Box (λ (b : Buf U32) → box b)
        """,
        """
        def esc : run Π (_ : Unit) → U32 :=
          withBuf U32 (toU64 2) (toU32 0) (Unit → U32) (λ (b : Buf U32) →
            λ (_ : Unit) →
              let (n, _b1) = bufLen b in
              asU32 n)
        """
      ]

      for src <- cases do
        assert {:error, msg} = check_src(src)
        assert msg =~ "withBuf result type must be Data (cannot contain a buffer)"
      end
    end

    test "refuses bufLen, bufGet, bufSet, bufSwap on non-Buf arguments" do
      for {op, expr} <- [
            {"bufLen", "bufLen (toU64 1)"},
            {"bufGet", "bufGet (toU64 1) (toU64 0)"},
            {"bufSet", "bufSet (toU64 1) (toU64 0) (toU32 0)"},
            {"bufSwap", "bufSwap (toU64 1) (toU64 0) (toU32 0)"}
          ] do
        src = "def bad : run U64 := let (x, _) = #{expr} in toU64 0"
        src = if op == "bufSet", do: "def bad : run U64 := #{expr}", else: src
        assert {:error, msg} = check_src(src)
        assert msg =~ "#{op} expects a Buf"
      end
    end

    test "refuses capturing a Buf or Buf-wrapper inside sliceFold, bytesFold, and unfold" do
      fold_direct = """
      def bad : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          withBuf U32 (toU64 4) (toU32 0) U64 (λ (b : Buf U32) →
            sliceFold U64 (toU64 0)
              (λ (_c : U8) → λ (_r : Slice) → λ (acc : U64) →
                let (n, _b1) = bufLen b in
                addi acc n)
              s)
      """

      assert {:error, msg} = check_src(fold_direct)
      assert msg =~ "cannot capture a buffer inside a repeated step"

      bytes_fold_wrap = """
      unboxed data RowState : Type where
        rs : Π (+ j : U64) → Π (row : Buf U32) → RowState

      def bad : run Π (+ s : Bytes) → U64 :=
        λ (+ s : Bytes) →
          withBuf U32 (toU64 4) (toU32 0) U64 (λ (b : Buf U32) →
            (λ (st : RowState) →
              bytesFold U64 (toU64 0)
                (λ (_c : U8) → λ (_r : Slice) → λ (acc : U64) →
                  match st motive (λ _ → U64)
                    | rs j _r => addi acc j)
                s)
              (rs (toU64 1) b))
      """

      assert {:error, msg} = check_src(bytes_fold_wrap)
      assert msg =~ "cannot capture a buffer inside a repeated step"

      unfold_direct = """
      def bad : run Π (b : Buf U32) → Stream U64 :=
        λ (b : Buf U32) →
          unfold (toU64 0) (λ (+ n : U64) →
            ((let (len, _b1) = bufLen b in addi n len), n))
      """

      assert {:error, msg} = check_src(unfold_direct)
      assert msg =~ "cannot capture a buffer inside a repeated step"
    end

    test "refuses Buf as session payload and in repr" do
      sess = """
      session Bad := send (Buf U32) end
      """

      assert {:error, msg} = check_src(sess)
      assert msg =~ "ill-formed payload"

      repr_src = """
      data Box : Type where
        box : Π (b : Buf U32) → Box

      repr Box := box => integer
      """

      assert {:error, msg} = check_src(repr_src)
      assert msg =~ "Buf U32"
    end

    test "full Levenshtein with flat Buf U32 checks and proves refl equations" do
      src = """
      unboxed data InitState : Type where
        ist : Π (+ j : U64) → Π (row : Buf U32) → InitState

      unboxed data RowState : Type where
        rs : Π (+ j : U64) → Π (+ diag : U32) → Π (+ left : U32) → Π (row : Buf U32) → RowState

      unboxed data OuterState : Type where
        os : Π (+ i : U32) → Π (row : Buf U32) → OuterState

      def min2 : run internal Π (+ x : U32) → Π (+ y : U32) → U32 :=
        λ (+ x : U32) → λ (+ y : U32) →
          match (lti x y) motive (λ _ → U32)
            | wtrue => x
            | wfalse => y

      def min3 : run internal Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → U32 :=
        λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) → min2 a (min2 b c)

      def cost : run internal Π (+ a : U8) → Π (+ b : U8) → U32 :=
        λ (+ a : U8) → λ (+ b : U8) →
          match (eqi a b) motive (λ _ → U32)
            | wtrue => toU32 0
            | wfalse => toU32 1

      def put-init : run internal Π (+ j : U64) → Π (+ j1 : U64) → Π (r : Buf U32) → InitState :=
        λ (+ j : U64) → λ (+ j1 : U64) → λ (r : Buf U32) →
          ist j1 (bufSet r j (asU32 j1))

      def init-row : run internal Π (+ b : Slice) → Π (row : Buf U32) → Buf U32 :=
        λ (+ b : Slice) → λ (row : Buf U32) →
          match (sliceFold InitState (ist (toU64 0) row)
                  (λ (_ : U8) → λ (_ : Slice) → λ (st : InitState) →
                    match st motive (λ _ → InitState)
                      | ist j r => put-init j (addi j (toU64 1)) r)
                  b)
          motive (λ _ → Buf U32)
            | ist _ r => r

      def cell-write : run internal Π (+ j : U64) → Π (+ up : U32) → Π (+ cur : U32) → Π (row : Buf U32) → RowState :=
        λ (+ j : U64) → λ (+ up : U32) → λ (+ cur : U32) → λ (row : Buf U32) →
          rs (addi j (toU64 1)) up cur (bufSet row j cur)

      def cell-up : run internal Π (+ c : U8) → Π (+ d : U8) → Π (+ j : U64) → Π (+ diag : U32) → Π (+ left : U32) → Π (+ up : U32) → Π (row : Buf U32) → RowState :=
        λ (+ c : U8) → λ (+ d : U8) → λ (+ j : U64) → λ (+ diag : U32) → λ (+ left : U32) → λ (+ up : U32) → λ (row : Buf U32) →
          cell-write j up (min3 (addi up (toU32 1)) (addi left (toU32 1)) (addi diag (cost c d))) row

      def step-cell : run internal Π (+ c : U8) → Π (+ d : U8) → Π (st : RowState) → RowState :=
        λ (+ c : U8) → λ (+ d : U8) → λ (st : RowState) →
          match st motive (λ _ → RowState)
            | rs j diag left row =>
                let (optUp, row1) = bufGet row j in
                (match optUp motive (λ _ → RowState)
                  | wsome up => cell-up c d j diag left up row1
                  | wnone => rs (addi j (toU64 1)) diag left row1)

      def step-row-go : run internal Π (+ c : U8) → Π (+ b : Slice) → Π (+ i : U32) → Π (+ nextI : U32) → Π (row : Buf U32) → OuterState :=
        λ (+ c : U8) → λ (+ b : Slice) → λ (+ i : U32) → λ (+ nextI : U32) → λ (row : Buf U32) →
          match (sliceFold RowState (rs (toU64 0) i nextI row)
                  (λ (d : U8) → λ (_ : Slice) → λ (rst : RowState) → step-cell c d rst)
                  b)
          motive (λ _ → OuterState)
            | rs _ _ _ row2 => os nextI row2

      def step-row : run internal Π (+ c : U8) → Π (+ b : Slice) → Π (st : OuterState) → OuterState :=
        λ (+ c : U8) → λ (+ b : Slice) → λ (st : OuterState) →
          match st motive (λ _ → OuterState)
            | os i row => step-row-go c b i (addi i (toU32 1)) row

      def levenshtein : run Π (+ a : Slice) → Π (+ b : Slice) → U32 :=
        λ (+ a : Slice) → λ (+ b : Slice) →
          match (eqi (sliceLen a) (toU64 0)) motive (λ _ → U32)
            | wtrue => asU32 (sliceLen b)
            | wfalse =>
                (match (eqi (sliceLen b) (toU64 0)) motive (λ _ → U32)
                  | wtrue => asU32 (sliceLen a)
                  | wfalse =>
                      withBuf U32 (sliceLen b) (toU32 0) U32 (λ (row0 : Buf U32) →
                        match (sliceFold OuterState (os (toU32 0) (init-row b row0))
                                (λ (c : U8) → λ (_ : Slice) → λ (ost : OuterState) → step-row c b ost)
                                a)
                        motive (λ _ → U32)
                          | os _ rowN =>
                              let (optAns, _rowDone) = bufGet rowN (subi (sliceLen b) (toU64 1)) in
                              (match optAns motive (λ _ → U32)
                                | wsome ans => ans
                                | wnone => toU32 0)))

      def lev-kitten : evidence {levenshtein b"kitten" b"sitting" ≡ toU32 3 : U32} := refl
      def lev-empty  : evidence {levenshtein b"" b"abc" ≡ toU32 3 : U32} := refl
      def lev-same   : evidence {levenshtein b"muro" b"muro" ≡ toU32 0 : U32} := refl
      """

      assert :ok = check_src(src)
    end
  end

  describe "Buf IR pipeline (elaborate, Check, Eval, Anf, Rep, Share, Loop)" do
    defp check_and_elab(src, opts \\ []) do
      {:ok, book} = Parser.parse(src)
      book_db = Muro.Prelude.for_check(book)
      assert :ok = Check.check_sig(book_db)
      emit_book = Muro.Prelude.for_emit(book)
      {emit_book, Muro.IR.elaborate(emit_book, opts)}
    end

    @lev_src File.read!(Path.expand("../examples/levenshtein_buf.muro", __DIR__))

    test "all four element kinds and ops elaborate, check, ANF, and evaluate accurately" do
      src = """
      def test-u8 : run U8 :=
        withBuf U8 (toU64 3) (toU8 7) U8 (λ (%1 b : Buf U8) →
          let (old, b1) = bufSwap b (toU64 1) (toU8 42) in
          let (now, _b2) = bufGet (bufSet b1 (toU64 99) (toU8 1)) (toU64 1) in
          match old motive (λ _ → U8)
            | wsome o =>
                (match now motive (λ _ → U8)
                  | wsome v => addi o v
                  | wnone => toU8 0)
            | wnone => toU8 0)

      def test-u32-oob : run U32 :=
        withBuf U32 (toU64 0) (toU32 5) U32 (λ (b : Buf U32) →
          let (n, b1) = bufLen b in
          let (v, _b2) = bufGet b1 n in
          match v motive (λ _ → U32)
            | wsome x => x
            | wnone => toU32 99)

      def test-u64-named-cb : run internal Π (b : Buf U64) → U64 :=
        λ (b : Buf U64) →
          let (n, b1) = bufLen (bufSet b (toU64 0) (toU64 123)) in
          let (v, _b2) = bufGet b1 (toU64 0) in
          match v motive (λ _ → U64)
            | wsome x => addi x n
            | wnone => toU64 0

      def call-named : run U64 :=
        withBuf U64 (toU64 4) (toU64 1) U64 test-u64-named-cb

      def test-i64 : run I64 :=
        withBuf I64 (toU64 2) (subi (toI64 0) (toI64 5)) I64 (λ (b : Buf I64) →
          let (old, b1) = bufSwap b (toU64 1) (toI64 10) in
          let (v, _b2) = bufGet b1 (toU64 1) in
          match old motive (λ _ → I64)
            | wsome o =>
                (match v motive (λ _ → I64)
                  | wsome x => addi o x
                  | wnone => toI64 0)
            | wnone => toI64 0)
      """

      {book, {:ok, funs}} = check_and_elab(src)
      assert :ok = Muro.IR.Check.check(funs, book: book)
      assert :ok = Muro.IR.Rep.check(funs, book)

      shared = Muro.IR.Share.funs(funs, book: book)
      assert :ok = Muro.IR.Check.check(shared, book: book)

      anf = Muro.IR.Anf.funs(funs, book: book)
      assert Muro.IR.Anf.anf?(anf)
      assert Muro.IR.Anf.unique_binders?(anf)
      assert :ok = Muro.IR.Check.check(anf, book: book)

      looped = Muro.IR.Loop.funs(shared, book: book)
      assert :ok = Muro.IR.Check.check(looped, book: book)

      for img <- [funs, shared, anf, looped] do
        assert {:ok, {:word, :u8, 49}} = Muro.IR.Eval.call(img, "test-u8", [])
        assert {:ok, {:word, :u32, 99}} = Muro.IR.Eval.call(img, "test-u32-oob", [])
        assert {:ok, {:word, :u64, 127}} = Muro.IR.Eval.call(img, "call-named", [])
        assert {:ok, {:word, :i64, 5}} = Muro.IR.Eval.call(img, "test-i64", [])
      end
    end

    test "withBuf non-lambda local function callback refuses c:lambda on default IR and works on closures IR" do
      src = """
      def run-cb : run Π (f : Π (b : Buf U32) → U64) → U64 :=
        λ (f : Π (b : Buf U32) → U64) →
          withBuf U32 (toU64 2) (toU32 0) U64 f
      """

      {book, res_default} = check_and_elab(src)
      assert {:error, "c:lambda: run run-cb"} = res_default

      {:ok, closures} = Muro.IR.elaborate(book, closures: true)
      assert :ok = Muro.IR.Check.check(closures, book: book, closures: true)
    end

    test "withBuf out of fuel in Muro.IR.Eval on oversized length" do
      src = """
      def big : run U64 :=
        withBuf U8 (toU64 10000000) (toU8 0) U64 (λ (b : Buf U8) →
          let (n, _b1) = bufLen b in n)
      """

      {_book, {:ok, funs}} = check_and_elab(src)
      assert {:error, :out_of_fuel} = Muro.IR.Eval.call(funs, "big", [], fuel: 100)
    end

    test "Levenshtein checks across all IR passes, marks inout, and evaluates identically" do
      {book, {:ok, funs}} = check_and_elab(@lev_src)
      {:ok, closures} = Muro.IR.elaborate(book, closures: true)
      shared = Muro.IR.Share.funs(funs, book: book)
      anf = Muro.IR.Anf.funs(funs, book: book)
      looped = Muro.IR.Loop.funs(shared, book: book)

      assert :ok = Muro.IR.Check.check(funs, book: book)
      assert :ok = Muro.IR.Check.check(shared, book: book)
      assert :ok = Muro.IR.Check.check(anf, book: book)
      assert :ok = Muro.IR.Check.check(looped, book: book)
      assert :ok = Muro.IR.Check.check(closures, book: book, closures: true)
      assert :ok = Muro.IR.Rep.check(funs, book)
      assert :ok = Muro.IR.Rep.check(looped, book)

      assert Muro.IR.Anf.anf?(anf)
      assert Muro.IR.Anf.unique_binders?(anf)

      step_cell = Enum.find(looped, &(&1.name == "step-cell"))
      step_row = Enum.find(looped, &(&1.name == "step-row"))
      assert step_cell.inout == "st"
      assert step_row.inout == "st"
      assert not Muro.IR.Loop.bfold?(looped)

      cases = [
        {"kitten", "sitting", 3},
        {"", "abc", 3},
        {"abc", "", 3},
        {"", "", 0},
        {"muro", "muro", 0},
        {"flaw", "lawn", 2},
        {"intention", "execution", 5}
      ]

      for img <- [funs, shared, anf, looped, closures] do
        for {a, b, expect} <- cases do
          assert {:ok, {:word, :u32, ^expect}} =
                   Muro.IR.Eval.call(img, "levenshtein", [{:bytes, a}, {:bytes, b}])
        end
      end
    end

    test "Muro.IR.Check rejects :reuse buffer binders, escaping with_buf, double use, and buffer fold captures" do
      reuse_param = [
        %{
          name: "bad_param",
          export: true,
          params: [{"b", {:buf, :u32}, :reuse}],
          ret: :u64,
          body: {:letp, "n", "_b", {:buf_len, {:var, "b"}}, {:var, "n"}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(reuse_param)
      assert Enum.any?(errs, &String.contains?(&1, "buffer layout with :reuse grade"))

      reuse_let = [
        %{
          name: "bad_let",
          export: true,
          params: [{"b", {:buf, :u32}, :affine}],
          ret: :u64,
          body:
            {:let, "b1", {:buf, :u32}, :reuse, {:var, "b"},
             {:letp, "n", "_b", {:buf_len, {:var, "b1"}}, {:var, "n"}}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(reuse_let)
      assert Enum.any?(errs, &String.contains?(&1, "buffer layout with :reuse grade"))

      escape_withbuf = [
        %{
          name: "bad_escape",
          export: true,
          params: [],
          ret: {:buf, :u32},
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine, {:var, "b"}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(escape_withbuf)
      assert Enum.any?(errs, &String.contains?(&1, "withBuf result contains a buffer"))

      double_use = [
        %{
          name: "bad_dup",
          export: true,
          params: [],
          ret: :u64,
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine,
             {:letp, "n1", "_b1", {:buf_len, {:var, "b"}},
              {:letp, "n2", "_b2", {:buf_len, {:var, "b"}},
               {:wrd, :u64, :add, [{:var, "n1"}, {:var, "n2"}]}}}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(double_use)
      assert Enum.any?(errs, &String.contains?(&1, "affine binder b used 2 times"))

      fold_capture = [
        %{
          name: "step0",
          export: false,
          generated: true,
          fold: true,
          params: [
            {"b", {:buf, :u32}, :affine},
            {"c", :u8, :reuse},
            {"r", :slice, :reuse},
            {"acc", :u64, :reuse}
          ],
          ret: :u64,
          body: {:letp, "n", "_b", {:buf_len, {:var, "b"}}, {:var, "n"}}
        },
        %{
          name: "bad_fold",
          export: true,
          params: [{"s", :slice, :reuse}],
          ret: :u64,
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine,
             {:bfold, "step0", [{"b", {:var, "b"}}], {:wrd, :u64, {:lit, :u64, 0}, []},
              {:var, "s"}}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(fold_capture)
      assert Enum.any?(errs, &String.contains?(&1, "capture b contains a buffer"))
    end

    test "a polymorphic data type instantiated at Buf keeps the buffer in its layout" do
      src = """
      data Box (A : Type) : Type where
        box : A → Box A

      data Wrap (A : Type) : Type where
        wrap : Box A → Wrap A

      data Hold (A : Type) : Type where
        hold : A → Hold A

      def idb : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
        λ (x : Box (Buf U32)) → x

      def idn : run Π (x : Box Nat) → Box Nat :=
        λ (x : Box Nat) → x

      def mk : run Π (b : Buf U32) → Box (Buf U32) :=
        λ (b : Buf U32) → box b

      def nest : run Π (b : Buf U32) → Wrap (Buf U32) :=
        λ (b : Buf U32) → wrap (box b)

      def pass : run Π (x : Box (Buf U32)) → Hold (Box (Buf U32)) :=
        λ (x : Box (Buf U32)) → hold x
      """

      {book, {:ok, funs}} = check_and_elab(src)
      assert :ok = Muro.IR.Check.check(funs, book: book)

      idb = Enum.find(funs, &(&1.name == "idb"))
      idn = Enum.find(funs, &(&1.name == "idn"))
      mk = Enum.find(funs, &(&1.name == "mk"))
      nest = Enum.find(funs, &(&1.name == "nest"))
      pass = Enum.find(funs, &(&1.name == "pass"))
      box_buf = {:data, "Box", [{:buf, :u32}]}

      assert [{"x", ^box_buf, :affine}] = idb.params
      assert ^box_buf = idb.ret
      assert [{"x", {:data, "Box"}, :affine}] = idn.params
      assert {:data, "Box"} = idn.ret
      assert {:data, "Wrap", [{:buf, :u32}]} = nest.ret
      assert {:data, "Hold", [^box_buf]} = pass.ret

      assert Muro.IR.Rep.type_layout(book, pi_dom(def_type(book, "idb"))) == box_buf
      assert Muro.IR.Rep.type_layout(book, pi_dom(def_type(book, "idn"))) == {:data, "Box"}
      assert Muro.IR.Check.contains_buf_lay?(box_buf, %{book: book})
      refute Muro.IR.Check.contains_buf_lay?({:data, "Box"}, %{book: book})
      refute Muro.IR.Check.contains_buf_lay?({:data, "List"}, %{book: book})

      assert :ok = Muro.IR.Check.check(Muro.IR.Anf.funs(funs, book: book), book: book)

      shared = Muro.IR.Share.funs(funs, book: book)
      assert :ok = Muro.IR.Check.check(shared, book: book)
      assert Enum.find(shared, &(&1.name == "idb")).body == idb.body

      reuse_param = [
        %{
          name: "bad_param",
          export: true,
          params: [{"x", box_buf, :reuse}],
          ret: :u64,
          body: {:wrd, :u64, {:lit, :u64, 0}, []}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(reuse_param)
      assert Enum.any?(errs, &String.contains?(&1, "buffer layout with :reuse grade"))

      reuse_let = [
        %{
          name: "bad_let",
          export: true,
          params: [{"x", box_buf, :affine}],
          ret: :u64,
          body: {:let, "y", box_buf, :reuse, {:var, "x"}, {:wrd, :u64, {:lit, :u64, 0}, []}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(reuse_let)
      assert Enum.any?(errs, &String.contains?(&1, "buffer layout with :reuse grade"))

      escape = [
        %{
          name: "bad_escape",
          export: true,
          params: [],
          ret: box_buf,
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine, {:con, "Box", "box", [{:var, "b"}]}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(escape, book: book)
      assert Enum.any?(errs, &String.contains?(&1, "withBuf result contains a buffer"))

      escape_match = [
        %{
          name: "bad_match",
          export: true,
          params: [],
          ret: {:buf, :u32},
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine,
             {:match, {:con, "Box", "box", [{:var, "b"}]}, [{:arm, "box", ["p"], {:var, "p"}}]}}
        }
      ]

      assert {:error, errs} = Muro.IR.Check.check(escape_match, book: book)
      assert Enum.any?(errs, &String.contains?(&1, "withBuf result contains a buffer"))

      caller = %{
        name: "call_box",
        export: true,
        params: [{"x", box_buf, :affine}],
        ret: :u64,
        body: {:call, "use", [{:call, "idb", [{:var, "x"}]}]}
      }

      anf = Muro.IR.Anf.funs([idb, caller])
      anf_caller = Enum.find(anf, &(&1.name == "call_box"))
      assert {:let, _, ^box_buf, :affine, {:call, "idb", _}, _} = find_let(anf_caller.body)

      assert mk.ret == box_buf

      dir = Path.join(System.tmp_dir!(), "muro_buf_poly_#{System.unique_integer([:positive])}")
      File.mkdir_p!(dir)
      on_exit(fn -> File.rm_rf!(dir) end)
      path = Path.join(dir, "poly.muro")

      File.write!(path, """
      data Box (A : Type) : Type where
        box : A → Box A

      def idb : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
        λ (x : Box (Buf U32)) → x

      def idn : run Π (x : Box Nat) → Box Nat :=
        λ (x : Box Nat) → x
      """)

      assert {:ok, [header, cpath]} = Muro.emit_c(path, nif: false)
      text = File.read!(header)
      sig = text |> String.split("\n") |> Enum.filter(&(&1 =~ "idb")) |> Enum.join("\n")
      assert sig =~ "Box"
      refute sig =~ "void *"

      {out, status} =
        System.cmd("cc", ["-Wall", "-Wextra", "-Werror", "-std=c11", "-c", cpath],
          cd: dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
    end

    defp def_type(book, name) do
      Enum.find(book, &(Map.get(&1, :name) == name)).type
    end

    defp pi_dom({:pi, _, a, _, _}), do: a
    defp pi_dom({:ann, t, _}), do: pi_dom(t)

    defp find_let({:let, _, _, _, _, _} = t), do: t
    defp find_let(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.find_value(&find_let/1)
    defp find_let(t) when is_list(t), do: Enum.find_value(t, &find_let/1)
    defp find_let(_), do: nil

    test "Muro.IR.Rep refuses Opt of buffer, buffer in a stream, and unfused buffer pairs" do
      unfused_pair = [
        %{
          name: "ret_pair",
          export: true,
          params: [{"b", {:buf, :u32}, :affine}],
          ret: {:pair, :u64, {:buf, :u32}},
          body: {:buf_len, {:var, "b"}}
        }
      ]

      assert {:error, "c:unboxed: run ret_pair: buffer in a pair"} =
               Muro.IR.Rep.check(unfused_pair, [])

      opt_buf = [
        %{
          name: "opt_buf",
          export: true,
          params: [{"x", {:opt, {:buf, :u32}}, :affine}],
          ret: :u64,
          body: {:wrd, :u64, {:lit, :u64, 0}, []}
        }
      ]

      assert {:error, "c:unboxed: run opt_buf: Opt of buffer"} = Muro.IR.Rep.check(opt_buf, [])

      stream_buf = [
        %{
          name: "mk_stream",
          export: true,
          params: [{"b", {:buf, :u32}, :affine}],
          ret: {:stream, {:buf, :u32}},
          body: {:stream, {:var, "b"}, [], "step0"}
        },
        %{
          name: "step0",
          export: false,
          generated: true,
          params: [{"b", {:buf, :u32}, :affine}],
          ret: {:pair, :u64, :u64},
          body: {:pair, {:wrd, :u64, {:lit, :u64, 0}, []}, {:wrd, :u64, {:lit, :u64, 0}, []}}
        }
      ]

      assert {:error, "c:unboxed: run mk_stream: buffer in a stream"} =
               Muro.IR.Rep.check(stream_buf, [])
    end

    test "Muro.IR.Share never hoists, CSEs, or inlines buffer operations or buffer-carrying wrappers" do
      # 1. Direct buffer parameter function called twice in a hand-built IR caller:
      # Share must NOT hoist the call into a :reuse let or inline it.
      buf_callee = %{
        name: "touch_buf",
        export: false,
        params: [{"b", {:buf, :u32}, :affine}],
        ret: :u64,
        body: {:letp, "n", "_b", {:buf_len, {:var, "b"}}, {:var, "n"}}
      }

      buf_caller = %{
        name: "call_twice_buf",
        export: true,
        params: [{"b", {:buf, :u32}, :affine}],
        ret: :u64,
        body:
          {:wrd, :u64, :add,
           [{:call, "touch_buf", [{:var, "b"}]}, {:call, "touch_buf", [{:var, "b"}]}]}
      }

      out1 = Muro.IR.Share.funs([buf_callee, buf_caller])
      assert Enum.find(out1, &(&1.name == "call_twice_buf")).body == buf_caller.body

      # 2. Wrapper data type holding Buf (without book: passed to Share!):
      # Share infers Box carries a buffer from constructor sites and must neither
      # hoist calls taking/returning Box nor inline functions touching Box.
      mk_box = %{
        name: "mk_box",
        export: false,
        params: [{"b", {:buf, :u32}, :affine}],
        ret: {:data, "Box"},
        body: {:con, "Box", "box", [{:var, "b"}]}
      }

      use_box = %{
        name: "use_box",
        export: false,
        params: [{"bx", {:data, "Box"}, :affine}],
        ret: :u64,
        body: {:wrd, :u64, {:lit, :u64, 1}, []}
      }

      wrap_caller = %{
        name: "wrap_caller",
        export: true,
        params: [{"bx", {:data, "Box"}, :affine}],
        ret: :u64,
        body:
          {:wrd, :u64, :add,
           [{:call, "use_box", [{:var, "bx"}]}, {:call, "use_box", [{:var, "bx"}]}]}
      }

      out2 = Muro.IR.Share.funs([mk_box, use_box, wrap_caller])
      assert Enum.find(out2, &(&1.name == "wrap_caller")).body == wrap_caller.body

      # 3. Linear Buf parameter with buffer op body must not crash relax_fun.
      lin_fun = %{
        name: "lin_buf",
        export: true,
        params: [{"b", {:buf, :u8}, :linear}],
        ret: :u64,
        body: {:letp, "n", "_b", {:buf_len, {:var, "b"}}, {:var, "n"}}
      }

      assert [lin_fun] == Muro.IR.Share.funs([lin_fun])
      assert [lin_fun] == Muro.IR.Share.funs([lin_fun], share: false)
    end
  end

  describe "C emission, normalize, and named refusals" do
    @moduletag timeout: 180_000

    @kinds_src """
    def test-u8 : run U8 :=
      withBuf U8 (toU64 3) (toU8 7) U8 (λ (%1 b : Buf U8) →
        let (old, b1) = bufSwap b (toU64 1) (toU8 42) in
        let (now, _b2) = bufGet (bufSet b1 (toU64 99) (toU8 1)) (toU64 1) in
        match old motive (λ _ → U8)
          | wsome o =>
              (match now motive (λ _ → U8)
                | wsome v => addi o v
                | wnone => toU8 0)
          | wnone => toU8 0)

    def test-u32-oob : run U32 :=
      withBuf U32 (toU64 0) (toU32 5) U32 (λ (b : Buf U32) →
        let (n, b1) = bufLen b in
        let (v, _b2) = bufGet b1 n in
        match v motive (λ _ → U32)
          | wsome x => x
          | wnone => toU32 99)

    def test-u64-named-cb : run internal Π (b : Buf U64) → U64 :=
      λ (b : Buf U64) →
        let (n, b1) = bufLen (bufSet b (toU64 0) (toU64 123)) in
        let (v, _b2) = bufGet b1 (toU64 0) in
        match v motive (λ _ → U64)
          | wsome x => addi x n
          | wnone => toU64 0

    def call-named : run U64 :=
      withBuf U64 (toU64 4) (toU64 1) U64 test-u64-named-cb

    def test-i64 : run I64 :=
      withBuf I64 (toU64 2) (subi (toI64 0) (toI64 5)) I64 (λ (b : Buf I64) →
        let (old, b1) = bufSwap b (toU64 1) (toI64 10) in
        let (v, _b2) = bufGet b1 (toU64 1) in
        match old motive (λ _ → I64)
          | wsome o =>
              (match v motive (λ _ → I64)
                | wsome x => addi o x
                | wnone => toI64 0)
          | wnone => toI64 0)
    """

    @touch_src """
    def touch : run U32 :=
      withBuf U32 (toU64 1) (toU32 7) U32 (λ (b : Buf U32) →
        let (v, _b1) = bufGet b (toU64 0) in
        match v motive (λ _ → U32)
          | wsome x => x
          | wnone => toU32 0)
    """

    @lev_cases [
      {"kitten", "sitting", 3},
      {"", "abc", 3},
      {"abc", "", 3},
      {"", "", 0},
      {"muro", "muro", 0},
      {"flaw", "lawn", 2},
      {"intention", "execution", 5}
    ]

    defp tmp_dir(tag) do
      dir = Path.join(System.tmp_dir!(), "muro_buf_#{tag}_#{System.unique_integer([:positive])}")
      File.mkdir_p!(dir)
      on_exit(fn -> File.rm_rf!(dir) end)
      dir
    end

    defp write_muro!(dir, name, src) do
      path = Path.join(dir, name)
      File.write!(path, src)
      path
    end

    defp cc!(dir, sources, bin) do
      {out, status} =
        System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11) ++ sources ++ ["-o", bin],
          cd: dir,
          stderr_to_stdout: true
        )

      if status == 0, do: :ok, else: flunk(out)
    end

    defp run_bin!(dir, bin) do
      {out, status} = System.cmd(Path.join(dir, bin), [], cd: dir, stderr_to_stdout: true)
      if status == 0, do: out, else: flunk(out)
    end

    test "a Buf in a polymorphic slot is c:unboxed, and a monomorphic Buf field still runs" do
      dir = tmp_dir("slot")

      pack =
        write_muro!(dir, "pack.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def mk : run Π (b : Buf U32) → Box (Buf U32) :=
          λ (b : Buf U32) → box b
        """)

      assert {:error, "c:unboxed: run mk: buffer in a polymorphic slot"} =
               Muro.emit_c(pack, nif: false)

      via =
        write_muro!(dir, "via.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def via : run Π (b : Buf U32) → Box (Buf U32) :=
          λ (b : Buf U32) →
            box (match 0 motive (λ _ → Buf U32)
              | 0 => b
              | suc _ => b)
        """)

      assert {:error, "c:unboxed: run via: buffer in a polymorphic slot"} =
               Muro.emit_c(via, nif: false)

      unpack =
        write_muro!(dir, "unpack.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def unmk : run Π (x : Box (Buf U32)) → U64 :=
          λ (x : Box (Buf U32)) →
            match x motive (λ _ → U64)
              | box b => let (n, _b) = bufLen b in n
        """)

      assert {:error, "c:unboxed: run unmk: buffer in a polymorphic slot"} =
               Muro.emit_c(unpack, nif: false)

      called =
        write_muro!(dir, "called.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def idb : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
          λ (x : Box (Buf U32)) → x

        def unmk : run Π (x : Box (Buf U32)) → U64 :=
          λ (x : Box (Buf U32)) →
            match (idb x) motive (λ _ → U64)
              | box b => let (n, _b) = bufLen b in n
        """)

      assert {:error, "c:unboxed: run unmk: buffer in a polymorphic slot"} =
               Muro.emit_c(called, nif: false)

      keep =
        write_muro!(dir, "keep.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        unboxed data Row : Type where
          row : Buf U32 → Row

        def idb : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
          λ (x : Box (Buf U32)) → x

        def skip : run Π (x : Box (Buf U32)) → U64 :=
          λ (x : Box (Buf U32)) →
            match x motive (λ _ → U64)
              | box b => toU64 0

        def packRow : run Π (b : Buf U32) → Row :=
          λ (b : Buf U32) → row b

        def len0 : run U64 :=
          withBuf U32 (toU64 4) (toU32 1) U64 (λ (b : Buf U32) →
            match (packRow b) motive (λ _ → U64)
              | row b2 => let (n, _b3) = bufLen b2 in n)
        """)

      assert {:ok, [kh, kc]} = Muro.emit_c(keep, nif: false)
      header = File.read!(kh)
      assert header =~ "muro__buf_u32"
      assert header =~ "len0"
      assert header =~ "idb"

      File.write!(Path.join(dir, "keep_main.c"), """
      #include <stdint.h>
      #include "keep.h"
      int main(void) {
        if (len0() != 4) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(kc), "keep_main.c"], "keep_bin")
      assert run_bin!(dir, "keep_bin") == ""
    end

    test "an unboxed struct in a polymorphic slot is refused, and a boxed struct still runs" do
      dir = tmp_dir("slot-struct")

      boxed = """
      data Box (A : Type) : Type where
        box : A → Box A

      data Row : Type where
        row : Buf U32 → Row

      def pack : run Π (b : Buf U32) → Box Row :=
        λ (b : Buf U32) → box (row b)

      def go : run U64 :=
        withBuf U32 (toU64 4) (toU32 9) U64 (λ (b : Buf U32) →
          match (pack b) motive (λ _ → U64)
            | box r =>
              match r motive (λ _ → U64)
                | row b2 => let (n, _b3) = bufLen b2 in n)
      """

      boxed_path = write_muro!(dir, "boxed.muro", boxed)
      assert :ok = Muro.check_file(boxed_path)
      assert {:ok, [_bh, bc]} = Muro.emit_c(boxed_path, nif: false)

      File.write!(Path.join(dir, "boxed_main.c"), """
      #include <stdint.h>
      #include "boxed.h"
      int main(void) {
        if (go() != 4) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(bc), "boxed_main.c"], "boxed_bin")
      assert run_bin!(dir, "boxed_bin") == ""

      unboxed =
        String.replace(boxed, "data Row : Type where", "unboxed data Row : Type where",
          global: false
        )

      unboxed_path = write_muro!(dir, "unboxed.muro", unboxed)
      assert :ok = Muro.check_file(unboxed_path)

      assert {:error, "c:unboxed: run pack: buffer in a polymorphic slot"} =
               Muro.emit_c(unboxed_path, nif: false)

      buf_load = """
      data Box (A : Type) : Type where
        box : A → Box A

      unboxed data Row : Type where
        row : Buf U32 → Row

      def unmk : run Π (x : Box Row) → U64 :=
        λ (x : Box Row) →
          match x motive (λ _ → U64)
            | box r =>
              match r motive (λ _ → U64)
                | row b2 => let (n, _b3) = bufLen b2 in n
      """

      buf_load_path = write_muro!(dir, "buf_load.muro", buf_load)
      assert :ok = Muro.check_file(buf_load_path)

      assert {:error, "c:unboxed: run unmk: buffer in a polymorphic slot"} =
               Muro.emit_c(buf_load_path, nif: false)

      word = """
      data Box (A : Type) : Type where
        box : A → Box A

      unboxed data Row : Type where
        row : U64 → Row

      def pack : run Π (n : U64) → Box Row :=
        λ (n : U64) → box (row n)
      """

      word_path = write_muro!(dir, "word.muro", word)
      assert :ok = Muro.check_file(word_path)

      assert {:error, "c:unboxed: run pack: unboxed value in a polymorphic slot"} =
               Muro.emit_c(word_path, nif: false)
    end

    test "compiled C matches the four element kinds and the Levenshtein cases" do
      dir = tmp_dir("c")
      kinds = write_muro!(dir, "kinds.muro", @kinds_src)
      assert :ok = Muro.check_file(kinds)
      assert {:ok, [kh, kc]} = Muro.emit_c(kinds, nif: false)
      kheader = File.read!(kh)
      assert kheader =~ "muro__FREE"
      assert kheader =~ "muro__buf_u8"
      assert kheader =~ "muro__buf_u32"
      assert kheader =~ "muro__buf_u64"
      assert kheader =~ "muro__buf_i64"

      for name <- ["testzdu8", "testzdu32zdoob", "callzdnamed", "testzdi64"] do
        assert kheader =~ name
      end

      File.write!(Path.join(dir, "kinds_main.c"), """
      #include <stdint.h>
      #include "kinds.h"
      int main(void) {
        if (testzdu8() != 49) return 1;
        if (testzdu32zdoob() != 99) return 2;
        if (callzdnamed() != 127) return 3;
        if (testzdi64() != 5) return 4;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [kc |> Path.basename(), "kinds_main.c"], "kinds_bin")
      assert run_bin!(dir, "kinds_bin") == ""

      lev_src = File.read!(Path.expand("../examples/levenshtein_buf.muro", __DIR__))
      lev = write_muro!(dir, "levenshtein_buf.muro", lev_src)
      assert :ok = Muro.check_file(lev)
      assert {:ok, [lh, lc]} = Muro.emit_c(lev, nif: false)
      lheader = File.read!(lh)
      assert lheader =~ "muro__FREE"
      assert lheader =~ "muro__buf_u32"
      assert lheader =~ "levenshtein"

      checks =
        Enum.map_join(@lev_cases, "\n", fn {a, b, expect} ->
          ~s|  if (levenshtein(of("#{a}"), of("#{b}")) != #{expect}) return 1;|
        end)

      File.write!(Path.join(dir, "lev_main.c"), """
      #include <stdint.h>
      #include <string.h>
      #include "levenshtein_buf.h"
      static muro__slice of(const char *s) {
        return muro__slice_of((const uint8_t *)s, strlen(s));
      }
      int main(void) {
      #{checks}
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(lc), "lev_main.c"], "lev_bin")
      assert run_bin!(dir, "lev_bin") == ""

      plain =
        write_muro!(dir, "plain.muro", """
        def id : run Π (+ n : U32) → U32 := λ (+ n : U32) → n
        """)

      assert {:ok, [ph, _pc]} = Muro.emit_c(plain, nif: false)
      pheader = File.read!(ph)
      refute pheader =~ "muro__FREE"
      refute pheader =~ "muro__buf_"
    end

    test "checker equations agree with the Levenshtein cases" do
      eqs =
        Enum.map_join(@lev_cases, "\n", fn {a, b, n} ->
          name = "lev-#{:erlang.phash2({a, b})}"

          """
          def #{name} : evidence {levenshtein b"#{a}" b"#{b}" ≡ toU32 #{n} : U32} := refl
          """
        end)

      src = File.read!(Path.expand("../examples/levenshtein_buf.muro", __DIR__)) <> "\n" <> eqs
      path = write_muro!(tmp_dir("nf"), "lev_eq.muro", src)
      assert :ok = Muro.check_file(path, fuel: 5_000_000)
    end

    test "execution backends other than C name the buffer refusal" do
      path = write_muro!(tmp_dir("refuse"), "touch.muro", @touch_src)
      assert :ok = Muro.check_file(path)

      assert {:error, "elixir: unsupported Buf in touch"} = Muro.emit_file(path, Touch)
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_rust(path)
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_zig(path)
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_js(path)
      assert {:error, "go: unsupported Buf in touch"} = Muro.emit_go(path)
      assert {:error, "python: unsupported Buf in touch"} = Muro.emit_python(path)
      assert {:error, "lean: unsupported Buf in touch"} = Muro.emit_lean(path)
      assert {:error, "v: unsupported Buf in touch"} = Muro.emit_v(path)
      assert {:error, "haskell: unsupported Buf in touch"} = Muro.emit_haskell(path)
      assert {:error, "bend: unsupported Buf in touch"} = Muro.emit_bend(path)
      assert {:error, "asm:scope: run touch: Buf"} = Muro.emit_asm(path)
      assert {:error, "mbi:buf in touch"} = Muro.emit_mbi(path)

      assert {:ok, wgsl} = Muro.emit_wgsl(path)
      assert wgsl =~ "Buf is outside the U32 fragment"

      assert {:ok, %{source: exunit}} = Muro.emit_exunit(path, TouchTest)
      assert is_binary(exunit)
      assert {:ok, json} = Muro.emit_family_json(path)
      assert is_binary(json)
      assert {:ok, mermaid} = Muro.emit_mermaid(path)
      assert is_binary(mermaid)
      assert {:ok, [_otp]} = Muro.emit_otp(path)
      assert {:ok, [_node]} = Muro.emit_node(path, :a)

      # The standalone fsm backend is gone. The order planner still does
      # not name a buffer: a book with no session is the old refusal.
      {:ok, loaded} = Muro.Load.file(path)
      book = Muro.Prelude.for_emit(loaded)

      assert {:error, fsm} = Muro.Emit.Fsm.prepare(book, path, [])
      assert fsm =~ "has no session to emit"
      refute fsm =~ "Buf"
    end

    test "asm skip keeps a Nat run beside a buffer run" do
      src = """
      def plain : run Nat := 0

      #{@touch_src}
      """

      path = write_muro!(tmp_dir("asm"), "mixed.muro", src)
      assert {:error, "asm:scope: run touch: Buf"} = Muro.emit_asm(path)
      assert {:ok, [s]} = Muro.emit_asm(path, skip_unsupported: true)
      text = File.read!(s)
      assert text =~ "plain"
      assert text =~ "Buf"
    end
  end
end
