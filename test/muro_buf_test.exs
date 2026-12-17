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
end
