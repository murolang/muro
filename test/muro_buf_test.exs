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

    test "allows + binder on a data type with + reusable function fields while refusing affine Buf captures" do
      ok_src = """
      data ReuseFn : Type where
        rf : Π (+ f : Nat → Nat) → ReuseFn

      def dupReuseFn : run Π (+ x : ReuseFn) → ReuseFn × ReuseFn :=
        λ (+ x : ReuseFn) → (x, x)

      def useReuseFn : run ReuseFn × ReuseFn :=
        dupReuseFn (rf (λ (n : Nat) → suc n))
      """

      assert :ok = check_src(ok_src)

      {:ok, book} = Parser.parse(ok_src)
      erased = Muro.Grade.erase_book(Muro.Prelude.for_emit(book))
      assert {:ok, funs} = Muro.IR.elaborate(erased, closures: true)
      assert :ok = IRCheck.check(funs, book: erased, closures: true)

      bad_capture_src = """
      data ReuseFn : Type where
        rf : Π (+ f : Nat → Nat) → ReuseFn

      def badEscape : run ReuseFn :=
        withBuf U32 (toU64 2) (toU32 0) ReuseFn (λ (b : Buf U32) →
          rf (λ (_n : Nat) →
            let (len, _b1) = bufLen b in
            toNat len))
      """

      assert {:error, msg} = check_src(bad_capture_src)
      assert msg =~ "affine variable used as reusable"

      # Muro.IR.Check also refuses capturing an affine buffer inside rf's + function field.
      {:ok, rf_book} =
        Parser.parse("""
        data ReuseFn : Type where
          rf : Π (+ f : Nat → Nat) → ReuseFn
        """)

      bad_ir = %{
        name: "badRf",
        export: true,
        params: [{"b", {:buf, :u32}, :affine}],
        ret: {:data, "ReuseFn"},
        body:
          {:con, "ReuseFn", "rf",
           [{:lam, "_n", :nat, :affine, {:letp, "len", "_b1", {:buf_len, {:var, "b"}}, :ze}}]}
      }

      assert {:error, errs} = IRCheck.check([bad_ir], book: rf_book, closures: true)
      assert Enum.any?(errs, &(&1 =~ "field of rf uses b as reusable"))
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
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_rattle(path)
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_zig(path)
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.emit_js(path)
      assert {:error, "go: unsupported Buf in touch"} = Muro.emit_go(path)
      assert {:error, "python: unsupported Buf in touch"} = Muro.emit_python(path)
      assert {:error, "lean: unsupported Buf in touch"} = Muro.emit_lean(path)
      assert {:error, "v: unsupported Buf in touch"} = Muro.emit_v(path)
      assert {:error, "haskell: unsupported Buf in touch"} = Muro.emit_haskell(path)
      assert {:error, "bend: unsupported Buf in touch"} = Muro.emit_bend(path)
      assert {:error, "cobol: unsupported Buf in touch"} = Muro.emit_cobol(path)
      assert {:error, "verilog: unsupported Buf in touch"} = Muro.emit_verilog(path)

      assert {:error, "verilog:scope: run touch: withBuf (Buf) is outside the Verilog fragment"} =
               Muro.emit_verilog(path, explain: true)

      assert {:error, "asm:scope: run touch: Buf"} = Muro.emit_asm(path)
      assert {:error, "mbi:buf in touch"} = Muro.emit_mbi(path)
      assert {:error, "elixir: unsupported Buf in touch"} = Muro.Run.eval(path, "touch", [])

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

      # Backend outline entry points refuse Buf identically to render.
      {:ok, loaded} = Muro.Load.file(path)
      book = Muro.Prelude.for_emit(loaded)

      assert {:error, "c:unsupported: run touch: Buf"} = Muro.Emit.Rust.outline(book, "touch")
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.Emit.Rattle.outline(book, "touch")
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.Emit.Zig.outline(book, "touch")
      assert {:error, "c:unsupported: run touch: Buf"} = Muro.Emit.JS.outline(book, "touch")
      assert {:error, "go: unsupported Buf in touch"} = Muro.Emit.Go.Pure.outline(book)

      assert {:error, "elixir: unsupported Buf in touch"} =
               Muro.Emit.outline(:elixir, book, path)

      # Levenshtein book with Buf-bearing data types also refuses without crashing.
      lev_path = Path.expand("../examples/levenshtein_buf.muro", __DIR__)
      assert {:error, "c:unsupported: run InitState: Buf"} = Muro.emit_rattle(lev_path)
      assert {:error, "cobol: unsupported Buf in InitState"} = Muro.emit_cobol(lev_path)
      assert {:error, "verilog: unsupported Buf in InitState"} = Muro.emit_verilog(lev_path)

      assert {:error, "elixir: unsupported Buf in InitState"} =
               Muro.Run.eval(lev_path, "levenshtein", [~s|b"a"|, ~s|b"b"|])

      {:ok, lev_loaded} = Muro.Load.file(lev_path)
      lev_book = Muro.Prelude.for_emit(lev_loaded)

      assert {:error, "c:unsupported: run InitState: Buf"} =
               Muro.Emit.Rust.outline(lev_book, "lev")

      assert {:error, "c:unsupported: run InitState: Buf"} =
               Muro.Emit.Rattle.outline(lev_book, "lev")

      assert {:error, "c:unsupported: run InitState: Buf"} =
               Muro.Emit.Zig.outline(lev_book, "lev")

      assert {:error, "c:unsupported: run InitState: Buf"} =
               Muro.Emit.JS.outline(lev_book, "lev")

      assert {:error, "go: unsupported Buf in InitState"} =
               Muro.Emit.Go.Pure.outline(lev_book)

      assert {:error, "elixir: unsupported Buf in InitState"} =
               Muro.Emit.outline(:elixir, lev_book, lev_path)

      # The standalone fsm backend is gone. The order planner still does
      # not name a buffer: a book with no session is the old refusal.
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

    test "refuses polymorphic, closure, data-wrapped closure, and reusable-seed Buf captures" do
      # Counterexample: polymorphic unfold aliasing a boxed Buf U32.
      unfold_alias = """
      data Box : Type where
        mkBox : Π (b : Buf U32) → Box

      def unbox-box : run internal Π (x : Box) → Buf U32 :=
        λ (x : Box) →
          match x motive (λ _ → Buf U32)
            | mkBox b => b

      def dup-via-unfold : run Π (-A : Type) → Π (x : A) → Stream A :=
        λ (-A : Type) → λ (x : A) →
          unfold tt (λ (_u : Unit) → (x, tt))

      def alias-unfold : run U32 :=
        withBuf U32 (toU64 1) (toU32 0) U32 (λ (b : Buf U32) →
          let (h1, t1) = uncons (dup-via-unfold Box (mkBox b)) in
          let (h2, _t2) = uncons t1 in
          let (old1, _b1_after) = bufSwap (unbox-box h1) (toU64 0) (toU32 99) in
          let (val2, _b2_after) = bufGet (unbox-box h2) (toU64 0) in
          match old1 motive (λ _ → U32)
            | wsome _ =>
                (match val2 motive (λ _ → U32)
                  | wsome v => v
                  | wnone => toU32 102)
            | wnone => toU32 103)

      def alias-unfold-proof : evidence {alias-unfold ≡ toU32 0 : U32} := refl
      """

      assert {:error, msg} = check_src(unfold_alias)
      assert msg =~ "dup-via-unfold body: cannot capture a non-Data value inside a repeated step"

      # Defense in depth: C emission gates on Muro.IR.Check even when called
      # directly on an unchecked book.
      {:ok, raw_book} = Parser.parse(unfold_alias)
      emit_book = Muro.Prelude.for_emit(raw_book)
      assert {:error, ir_msg} = Muro.Emit.C.prepare(emit_book, "alias_unfold")
      assert ir_msg =~ "c:ir:"
      assert ir_msg =~ "uses x as reusable"

      # Closure capturing Buf inside sliceFold and bytesFold.
      clo_slice = """
      def clo-slicefold : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          withBuf U32 (toU64 1) (toU32 0) U32 (λ (b : Buf U32) →
            (λ (g : Π (c : U8) → U32) →
              sliceFold U32 (toU32 0)
                (λ (c : U8) → λ (_r : Slice) → λ (acc : U32) → addi acc (g c))
                s)
              (λ (c : U8) →
                let (old, _b1) = bufSwap b (toU64 0) (asU32 c) in
                match old motive (λ _ → U32)
                  | wsome v => v
                  | wnone => toU32 0))
      """

      assert {:error, msg} = check_src(clo_slice)
      assert msg =~ "cannot capture a non-Data value inside a repeated step"

      clo_bytes =
        clo_slice
        |> String.replace("Π (+ s : Slice)", "Π (+ s : Bytes)")
        |> String.replace("λ (+ s : Slice)", "λ (+ s : Bytes)")
        |> String.replace("sliceFold", "bytesFold")

      assert {:error, msg} = check_src(clo_bytes)
      assert msg =~ "cannot capture a non-Data value inside a repeated step"

      # Data wrapping a closure captured in sliceFold.
      clo_data = """
      data Clo : Type where
        mkClo : Π (f : Π (u : Unit) → U32) → Clo

      def clo-data-fold : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          withBuf U32 (toU64 1) (toU32 0) U32 (λ (b : Buf U32) →
            (λ (c : Clo) →
              sliceFold U32 (toU32 0)
                (λ (_ch : U8) → λ (_r : Slice) → λ (acc : U32) →
                  match c motive (λ _ → U32)
                    | mkClo f => addi acc (f tt))
                s)
              (mkClo (λ (_u : Unit) →
                let (old, _b1) = bufSwap b (toU64 0) (toU32 55) in
                match old motive (λ _ → U32)
                  | wsome v => v
                  | wnone => toU32 0)))
      """

      assert {:error, msg} = check_src(clo_data)
      assert msg =~ "cannot capture a non-Data value inside a repeated step"

      # Reusable + closure seed in unfold capturing Buf.
      seed_clo = """
      def alias-seed : run U32 :=
        withBuf U32 (toU64 1) (toU32 0) U32 (λ (b : Buf U32) →
          let (h1, t1) = uncons (unfold
            (λ (_u : Unit) →
              let (old, _b1) = bufSwap b (toU64 0) (toU32 99) in
              match old motive (λ _ → U32)
                | wsome v => v
                | wnone => toU32 0)
            (λ (+ f : Π (_u : Unit) → U32) → (f tt, f))) in
          let (h2, _t2) = uncons t1 in
          addi h1 h2)
      """

      assert {:error, msg} = check_src(seed_clo)
      assert msg =~ "affine variable used as reusable"

      # Parameterized module capturing abstract param T inside sliceFold.
      dir = tmp_dir("param_cap")

      write_muro!(dir, "duplib.muro", """
      param T : spec Type

      data ListT : Type where
        nilT : ListT
        consT : Π (h : T) → Π (t : ListT) → ListT

      def dup-slice : run Π (x : T) → Π (+ s : Slice) → ListT :=
        λ (x : T) → λ (+ s : Slice) →
          sliceFold ListT nilT
            (λ (_c : U8) → λ (_rest : Slice) → λ (acc : ListT) → consT x acc)
            s
      """)

      use_path =
        write_muro!(dir, "use_dup.muro", """
        import "duplib.muro"

        data T : Type where
          mkBox : Π (b : Buf U32) → T
        """)

      assert {:error, msg} = Muro.check_file(use_path)
      assert msg =~ "cannot capture a buffer inside a repeated step"

      # Valid plain Data, Atom, and + reusable function captures still check.
      valid_caps = """
      def data-and-atom-fold : run Π (n : U32) → Π (a : Atom) → Π (+ s : Slice) → U32 :=
        λ (n : U32) → λ (a : Atom) → λ (+ s : Slice) →
          sliceFold U32 (toU32 0)
            (λ (_c : U8) → λ (_r : Slice) → λ (acc : U32) →
              match a motive (λ _ → U32)
                | :add => addi acc n
                | :keep => acc)
            s

      def reuse-fn-unfold : run Π (+ f : Π (n : Nat) → Nat) → Stream Nat :=
        λ (+ f : Π (n : Nat) → Nat) →
          unfold 0 (λ (+ k : Nat) → (f k, suc k))
      """

      assert :ok = check_src(valid_caps)
    end

    test "C polymorphic-slot guards cover let, WBool, Opt, Atom, withBuf, and nested Box (Box (Buf U32))" do
      dir = tmp_dir("slot_holes")

      unboxed_cases = [
        {"let_unpack",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (b : Box PairU) → U32 :=
           λ (b : Box PairU) →
             match b motive (λ _ → U32)
               | mkBox p =>
                   (λ (q : PairU) →
                     match q motive (λ _ → U32)
                       | mkP x y => addi x y) p
         """},
        {"wbool_unpack",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (+ flg : WBool) → Π (b : Box PairU) → PairU :=
           λ (+ flg : WBool) → λ (b : Box PairU) →
             match b motive (λ _ → PairU)
               | mkBox p =>
                   match flg motive (λ _ → PairU)
                     | wtrue => p
                     | wfalse => mkP (toU32 1) (toU32 2)
         """},
        {"wbool_pack_mixed",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (+ flg : WBool) → Π (b : Box PairU) → Box PairU :=
           λ (+ flg : WBool) → λ (b : Box PairU) →
             match b motive (λ _ → Box PairU)
               | mkBox p =>
                   mkBox (match flg motive (λ _ → PairU)
                     | wtrue => p
                     | wfalse => mkP (toU32 1) (toU32 2))
         """},
        {"opt_unpack",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (+ o : Opt U32) → Π (b : Box PairU) → PairU :=
           λ (+ o : Opt U32) → λ (b : Box PairU) →
             match b motive (λ _ → PairU)
               | mkBox p =>
                   match o motive (λ _ → PairU)
                     | wsome _ => p
                     | wnone => mkP (toU32 1) (toU32 2)
         """},
        {"opt_pack_mixed",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (+ o : Opt U32) → Π (b : Box PairU) → Box PairU :=
           λ (+ o : Opt U32) → λ (b : Box PairU) →
             match b motive (λ _ → Box PairU)
               | mkBox p =>
                   mkBox (match o motive (λ _ → PairU)
                     | wsome _ => p
                     | wnone => mkP (toU32 1) (toU32 2))
         """},
        {"atom_unpack",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (a : Atom) → Π (b : Box PairU) → PairU :=
           λ (a : Atom) → λ (b : Box PairU) →
             match b motive (λ _ → PairU)
               | mkBox p =>
                   match a motive (λ _ → PairU)
                     | :ok => p
                     | :err => mkP (toU32 1) (toU32 2)
         """},
        {"atom_pack_mixed",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (a : Atom) → Π (b : Box PairU) → Box PairU :=
           λ (a : Atom) → λ (b : Box PairU) →
             match b motive (λ _ → Box PairU)
               | mkBox p =>
                   mkBox (match a motive (λ _ → PairU)
                     | :ok => p
                     | :err => mkP (toU32 1) (toU32 2))
         """},
        {"withbuf_tail_slot",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (b : Box PairU) → PairU :=
           λ (b : Box PairU) →
             match b motive (λ _ → PairU)
               | mkBox p =>
                   withBuf U32 (toU64 1) (toU32 0) PairU (λ (_r : Buf U32) → p)
         """},
        {"withbuf_match_slot",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         data Box (A : Type) : Type where
           mkBox : Π (v : A) → Box A
         def go : run Π (b : Box PairU) → U32 :=
           λ (b : Box PairU) →
             match b motive (λ _ → U32)
               | mkBox p =>
                   match (withBuf U32 (toU64 1) (toU32 0) PairU (λ (_r : Buf U32) → p)) motive (λ _ → U32)
                     | mkP x y => addi x y
         """},
        {"poly_fn_unboxed",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU
         def id-poly : run Π (-A : Type) → Π (x : A) → A :=
           λ (-A : Type) → λ (x : A) → x
         def go : run PairU := id-poly PairU (mkP (toU32 3) (toU32 4))
         """}
      ]

      for {tag, src} <- unboxed_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)

        assert {:error, "c:unboxed: run go: unboxed value in a polymorphic slot"} =
                 Muro.emit_c(p, nif: false)
      end

      nested_buf_cases = [
        {"nested_buflen",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         def go : run Π (x : Box (Box (Buf U32))) → U64 :=
           λ (x : Box (Box (Buf U32))) →
             match x motive (λ _ → U64)
               | box inner =>
                   match inner motive (λ _ → U64)
                     | box b => let (n, _b1) = bufLen b in n
         """},
        {"nested_bufset",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         def go : run Π (x : Box (Box (Buf U32))) → Buf U32 :=
           λ (x : Box (Box (Buf U32))) →
             match x motive (λ _ → Buf U32)
               | box inner =>
                   match inner motive (λ _ → Buf U32)
                     | box b => bufSet b (toU64 0) (toU32 1)
         """},
        {"nested_call",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         def get-len : run internal Π (b : Buf U32) → U64 :=
           λ (b : Buf U32) → let (n, _b1) = bufLen b in n
         def go : run Π (x : Box (Box (Buf U32))) → U64 :=
           λ (x : Box (Box (Buf U32))) →
             match x motive (λ _ → U64)
               | box inner =>
                   match inner motive (λ _ → U64)
                     | box b => get-len b
         """},
        {"nested_ret",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         def go : run Π (x : Box (Box (Buf U32))) → Buf U32 :=
           λ (x : Box (Box (Buf U32))) →
             match x motive (λ _ → Buf U32)
               | box inner =>
                   match inner motive (λ _ → Buf U32)
                     | box b => b
         """},
        {"nested_unboxed_row",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU
         def go : run Π (x : Box (Box RowU)) → RowU :=
           λ (x : Box (Box RowU)) →
             match x motive (λ _ → RowU)
               | box inner =>
                   match inner motive (λ _ → RowU)
                     | box r => r
         """},
        {"poly_fn_buf",
         """
         def id-poly : run Π (-A : Type) → Π (x : A) → A :=
           λ (-A : Type) → λ (x : A) → x
         def go : run Π (b : Buf U32) → Buf U32 :=
           λ (b : Buf U32) → id-poly (Buf U32) b
         """}
      ]

      for {tag, src} <- nested_buf_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)

        assert {:error, "c:unboxed: run go: buffer in a polymorphic slot"} =
                 Muro.emit_c(p, nif: false)
      end

      # Valid boxed/scalar slot unpacking and packing across let, WBool, Opt,
      # Atom, and withBuf compile cleanly with -Wall -Wextra -Werror and run.
      valid_path =
        write_muro!(dir, "valid_slots.muro", """
        data Box (A : Type) : Type where
          mkBox : A → Box A

        data Tok : Type where
          tok : Nat → Tok

        def tokNat : run Π (t : Tok) → Nat :=
          λ (t : Tok) → match t motive (λ _ → Nat) | tok n => n

        def let-tok : run Π (b : Box Tok) → Nat :=
          λ (b : Box Tok) →
            match b motive (λ _ → Nat)
              | mkBox p => (λ (q : Tok) → tokNat q) p

        def wbool-tok : run Π (+ flg : WBool) → Π (b : Box Tok) → Nat :=
          λ (+ flg : WBool) → λ (b : Box Tok) →
            match b motive (λ _ → Nat)
              | mkBox p =>
                  tokNat (match flg motive (λ _ → Tok)
                    | wtrue => p
                    | wfalse => tok 7)

        def opt-tok : run Π (+ o : Opt U32) → Π (b : Box Tok) → Nat :=
          λ (+ o : Opt U32) → λ (b : Box Tok) →
            match b motive (λ _ → Nat)
              | mkBox p =>
                  tokNat (match o motive (λ _ → Tok)
                    | wsome _ => p
                    | wnone => tok 8)

        def atom-tok : run Π (a : Atom) → Π (b : Box Tok) → Nat :=
          λ (a : Atom) → λ (b : Box Tok) →
            match b motive (λ _ → Nat)
              | mkBox p =>
                  tokNat (match a motive (λ _ → Tok)
                    | :ok => p
                    | :err => tok 9)

        def pack-wbool-tok : run Π (+ flg : WBool) → Π (b : Box Tok) → Box Tok :=
          λ (+ flg : WBool) → λ (b : Box Tok) →
            match b motive (λ _ → Box Tok)
              | mkBox p =>
                  mkBox (match flg motive (λ _ → Tok)
                    | wtrue => p
                    | wfalse => tok 11)

        def withbuf-slot-u32 : run Π (b : Box U32) → U32 :=
          λ (b : Box U32) →
            match b motive (λ _ → U32)
              | mkBox p =>
                  withBuf U32 (toU64 2) (toU32 0) U32 (λ (_r : Buf U32) → p)

        def nested-unused-buf : run Π (x : Box (Box (Buf U32))) → U64 :=
          λ (x : Box (Box (Buf U32))) →
            match x motive (λ _ → U64)
              | mkBox inner =>
                  match inner motive (λ _ → U64)
                    | mkBox _b => toU64 77

        def mk-tok-box : run Π (n : Nat) → Box Tok := λ (n : Nat) → mkBox (tok n)
        def mk-u32-box : run Π (n : U32) → Box U32 := λ (n : U32) → mkBox n
        def atom-ok : run Atom := :ok
        def atom-err : run Atom := :err
        """)

      assert :ok = Muro.check_file(valid_path)
      assert {:ok, [_vh, vc]} = Muro.emit_c(valid_path, nif: false)

      File.write!(Path.join(dir, "valid_main.c"), """
      #include <stdint.h>
      #include "valid_slots.h"
      int main(void) {
        if (letzdtok(mkzdtokzdbox(42)) != 42) return 1;
        if (wboolzdtok(1, mkzdtokzdbox(5)) != 5) return 2;
        if (wboolzdtok(0, mkzdtokzdbox(5)) != 7) return 3;
        muro__opt_u32 some = {1, 0};
        muro__opt_u32 none = {0, 0};
        if (optzdtok(some, mkzdtokzdbox(6)) != 6) return 4;
        if (optzdtok(none, mkzdtokzdbox(6)) != 8) return 5;
        if (atomzdtok(atomzdok(), mkzdtokzdbox(12)) != 12) return 6;
        if (atomzdtok(atomzderr(), mkzdtokzdbox(12)) != 9) return 7;
        if (letzdtok(packzdwboolzdtok(1, mkzdtokzdbox(13))) != 13) return 8;
        if (letzdtok(packzdwboolzdtok(0, mkzdtokzdbox(13))) != 11) return 9;
        if (withbufzdslotzdu32(mkzdu32zdbox(55)) != 55) return 10;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(vc), "valid_main.c"], "valid_bin")
      assert run_bin!(dir, "valid_bin") == ""
    end

    test "spec aliases to Buf refuse across non-C backends, compile in C, respect shadowing, and detect cycles" do
      dir = tmp_dir("spec_alias")

      alias_path =
        write_muro!(dir, "alias_buf.muro", """
        def MyBuf : spec Type := Buf U32

        def id-buf : run Π (b : MyBuf) → MyBuf :=
          λ (b : MyBuf) → b
        """)

      assert :ok = Muro.check_file(alias_path)
      assert {:error, "elixir: unsupported Buf in id-buf"} = Muro.emit_file(alias_path, AliasBuf)
      assert {:error, "c:unsupported: run id-buf: Buf"} = Muro.emit_rust(alias_path)
      assert {:error, "c:unsupported: run id-buf: Buf"} = Muro.emit_rattle(alias_path)
      assert {:error, "c:unsupported: run id-buf: Buf"} = Muro.emit_zig(alias_path)
      assert {:error, "c:unsupported: run id-buf: Buf"} = Muro.emit_js(alias_path)
      assert {:error, "go: unsupported Buf in id-buf"} = Muro.emit_go(alias_path)
      assert {:error, "python: unsupported Buf in id-buf"} = Muro.emit_python(alias_path)
      assert {:error, "lean: unsupported Buf in id-buf"} = Muro.emit_lean(alias_path)
      assert {:error, "v: unsupported Buf in id-buf"} = Muro.emit_v(alias_path)
      assert {:error, "haskell: unsupported Buf in id-buf"} = Muro.emit_haskell(alias_path)
      assert {:error, "bend: unsupported Buf in id-buf"} = Muro.emit_bend(alias_path)
      assert {:error, "cobol: unsupported Buf in id-buf"} = Muro.emit_cobol(alias_path)
      assert {:error, "verilog: unsupported Buf in id-buf"} = Muro.emit_verilog(alias_path)

      assert {:error,
              "verilog:scope: run id-buf: parameter b uses Buf, which is outside the Verilog fragment"} =
               Muro.emit_verilog(alias_path, explain: true)

      assert {:error, "asm:scope: run id-buf: Buf"} = Muro.emit_asm(alias_path)
      assert {:error, "mbi:buf in id-buf"} = Muro.emit_mbi(alias_path)

      assert {:error, "elixir: unsupported Buf in id-buf"} =
               Muro.Run.eval(alias_path, "id-buf", [])

      assert {:ok, [ah, ac]} = Muro.emit_c(alias_path, nif: false)
      assert File.read!(ah) =~ "muro__buf_u32 idzdbuf(muro__buf_u32 b);"
      assert :ok = cc!(dir, ["-c", Path.basename(ac)], "alias_buf.o")

      # Spec alias inside a constructor field compiles and runs in C.
      field_path =
        write_muro!(dir, "alias_field.muro", """
        def MyBuf : spec Type := Buf U32

        data Wrap : Type where
          mkW : Π (b : MyBuf) → Wrap

        def wrap-buf : run internal Π (b : Buf U32) → Wrap :=
          λ (b : Buf U32) → mkW b

        def go : run U64 :=
          withBuf U32 (toU64 3) (toU32 0) U64 (λ (b : Buf U32) →
            match (wrap-buf b) motive (λ _ → U64)
              | mkW b2 => let (n, _b3) = bufLen b2 in n)
        """)

      assert :ok = Muro.check_file(field_path)
      assert {:ok, [_fh, fc]} = Muro.emit_c(field_path, nif: false)

      File.write!(Path.join(dir, "field_main.c"), """
      #include <stdint.h>
      #include "alias_field.h"
      int main(void) {
        if (go() != 3) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(fc), "field_main.c"], "field_bin")
      assert run_bin!(dir, "field_bin") == ""

      # Local type parameter shadowing an unused Buf spec alias is not refused.
      shadow_path =
        write_muro!(dir, "shadow_alias.muro", """
        def MyBuf : spec Type := Buf U32
        def id : run Π (-MyBuf : Type) → Π (x : MyBuf) → MyBuf :=
          λ (-MyBuf : Type) → λ (x : MyBuf) → x
        def ok : run Nat := id Nat 0
        """)

      assert :ok = Muro.check_file(shadow_path)
      assert {:ok, _} = Muro.emit_rust(shadow_path)
      assert {:ok, _} = Muro.emit_file(shadow_path, ShadowAlias)

      # Cyclic spec aliases terminate cleanly without looping.
      {:ok, cyc_book} =
        Parser.parse("""
        def Loop : spec Type := Loop
        def ok : run Nat := 0
        """)

      assert :ok = Muro.Emit.BufRefuse.prepare(cyc_book, :rust)
      assert :opaque = Muro.IR.Rep.type_layout(cyc_book, {:var, "Loop"})
    end

    test "withBuf accepts local-variable, partially applied, and spec-aliased %1 linear callbacks" do
      dir = tmp_dir("lin_cb")

      local_cb = """
      def apply-with : run Π (cb : Π (%1 b : Buf U32) → U64) → U64 :=
        λ (cb : Π (%1 b : Buf U32) → U64) →
          withBuf U32 (toU64 3) (toU32 0) U64 cb
      """

      assert :ok = check_src(local_cb)
      {:ok, lbook} = Parser.parse(local_cb)
      lemit = Muro.Prelude.for_emit(lbook)
      assert {:ok, cfuns} = Muro.IR.elaborate(lemit, closures: true)
      assert :ok = Muro.IR.Check.check(cfuns, book: lemit, closures: true)

      spec_cb = """
      def LinCb : spec Type := Π (%1 b : Buf U32) → U64

      def my-cb : run LinCb :=
        λ (%1 b : Buf U32) → let (n, _b1) = bufLen b in n

      def go : run U64 :=
        withBuf U32 (toU64 3) (toU32 0) U64 my-cb
      """

      assert :ok = check_src(spec_cb)

      # Erased callback parameter is still refused.
      erased_cb = """
      def bad : run Π (cb : Π (-b : Buf U32) → U64) → U64 :=
        λ (cb : Π (-b : Buf U32) → U64) →
          withBuf U32 (toU64 3) (toU32 0) U64 cb
      """

      assert {:error, _} = check_src(erased_cb)

      partial_path =
        write_muro!(dir, "partial_lin.muro", """
        def lin-cb : run internal Π (+ x : U32) → Π (%1 b : Buf U32) → U32 :=
          λ (+ x : U32) → λ (%1 b : Buf U32) →
            let (n, _b1) = bufLen b in addi x (asU32 n)

        def go : run U32 :=
          withBuf U32 (toU64 3) (toU32 0) U32 (lin-cb (toU32 5))

        def go-ok : evidence {go ≡ toU32 8 : U32} := refl
        """)

      assert :ok = Muro.check_file(partial_path)
      assert {:ok, [_ph, pc]} = Muro.emit_c(partial_path, nif: false)

      File.write!(Path.join(dir, "partial_main.c"), """
      #include <stdint.h>
      #include "partial_lin.h"
      int main(void) {
        if (go() != 8) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(pc), "partial_main.c"], "partial_bin")
      assert run_bin!(dir, "partial_bin") == ""
    end

    test "C runtime covers multi-header ALLOC/FREE, bump arena, c_prefix, NIF, recursive Nat loop, boundary cases, and Loop helper buf_op?" do
      dir = tmp_dir("c_runtime")

      # 1. Including plain.h before buf.h keeps muro__FREE mapped to free(p).
      plain_p =
        write_muro!(dir, "plain.muro", "def id : run Π (+ n : U32) → U32 := λ (+ n : U32) → n\n")

      buf_p = write_muro!(dir, "buf.muro", @touch_src)
      assert {:ok, [ph, _pc]} = Muro.emit_c(plain_p, nif: false)
      assert {:ok, [bh, _bc]} = Muro.emit_c(buf_p, nif: false)

      File.write!(Path.join(dir, "macro_check.c"), """
      #include <stdio.h>
      #include <stdlib.h>
      #include "#{Path.basename(ph)}"
      #include "#{Path.basename(bh)}"
      #define STR1(x) #x
      #define STR(x) STR1(x)
      int main(void) {
        printf("ALLOC=%s FREE=%s\\n", STR(muro__ALLOC(16)), STR(muro__FREE(ptr)));
        return 0;
      }
      """)

      assert :ok = cc!(dir, ["macro_check.c"], "macro_bin")
      assert run_bin!(dir, "macro_bin") == "ALLOC=malloc(16) FREE=free(ptr)\n"

      # 2. Custom bump-arena muro__ALLOC (without defining muro__FREE) gets no-op free.
      lev_p =
        write_muro!(
          dir,
          "lev.muro",
          File.read!(Path.expand("../examples/levenshtein_buf.muro", __DIR__))
        )

      assert {:ok, [_lh, lc]} = Muro.emit_c(lev_p, nif: false)

      File.write!(Path.join(dir, "arena_driver.c"), """
      #include <stdint.h>
      #include <stdlib.h>
      #include <string.h>
      static uint8_t arena[4096];
      static size_t arena_pos = 0;
      static void *my_alloc(size_t n) {
        size_t aligned = (n + 7) & ~(size_t)7;
        if (arena_pos + aligned > sizeof(arena)) abort();
        void *p = arena + arena_pos;
        arena_pos += aligned;
        return p;
      }
      #define muro__ALLOC(n) my_alloc(n)
      #include "#{Path.basename(lc)}"
      static muro__slice of(const char *s) {
        return muro__slice_of((const uint8_t *)s, strlen(s));
      }
      int main(void) {
        if (levenshtein(of("kitten"), of("sitting")) != 3) return 1;
        if (arena_pos == 0) return 2;
        return 0;
      }
      """)

      assert :ok = cc!(dir, ["arena_driver.c"], "arena_bin")
      assert run_bin!(dir, "arena_bin") == ""

      # 3. c_prefix option on levenshtein_buf.
      lev_pref_p =
        write_muro!(
          dir,
          "lev_pref.muro",
          File.read!(Path.expand("../examples/levenshtein_buf.muro", __DIR__))
        )

      assert {:ok, [_lph, lpc]} = Muro.emit_c(lev_pref_p, nif: false, c_prefix: "my_")

      File.write!(Path.join(dir, "pref_main.c"), """
      #include <stdint.h>
      #include <string.h>
      #include "lev_pref.h"
      static muro__slice of(const char *s) {
        return muro__slice_of((const uint8_t *)s, strlen(s));
      }
      int main(void) {
        if (my_levenshtein(of("kitten"), of("sitting")) != 3) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(lpc), "pref_main.c"], "pref_bin")
      assert run_bin!(dir, "pref_bin") == ""

      # 4. Default nif: true emit on a Nat run using withBuf.
      nat_buf_p =
        write_muro!(dir, "natbuf.muro", """
        def nat-buf : run Nat :=
          withBuf U32 (toU64 3) (toU32 4) Nat (λ (b : Buf U32) →
            let (v, _b1) = bufGet (bufSet b (toU64 1) (toU32 9)) (toU64 1) in
            match v motive (λ _ → Nat)
              | wsome x => toNat x
              | wnone => 0)
        """)

      assert {:ok, files} = Muro.emit_c(nat_buf_p)
      assert Enum.any?(files, &String.ends_with?(&1, "natbuf.h"))
      assert Enum.any?(files, &String.ends_with?(&1, "natbuf.c"))

      # 5. Recursive Nat loop threading Buf + nested withBuf + n=0 / UINT64_MAX / negative I64.
      edge_p =
        write_muro!(dir, "edge_rec.muro", """
        def max-u64 : run internal U64 := subi (toU64 0) (toU64 1)

        def edge-cases : run U64 :=
          withBuf U8 (toU64 0) (toU8 9) U64 (λ (b : Buf U8) →
            let (n0, b) = bufLen (bufSet b (toU64 0) (toU8 1)) in
            let (s0, _b) = bufSwap b (toU64 0) (toU8 2) in
            match s0 motive (λ _ → U64)
              | wsome _ => toU64 999
              | wnone =>
                  withBuf I64 (toU64 2) (subi (toI64 0) (toI64 1)) U64 (λ (bi : Buf I64) →
                    let (oob, bi1) = bufGet (bufSet bi max-u64 (toI64 42)) max-u64 in
                    match oob motive (λ _ → U64)
                      | wsome _ => toU64 888
                      | wnone =>
                          let (_, bi2) = bufSwap bi1 (toU64 1) (subi (toI64 0) (toI64 7)) in
                          let (okv, _bi3) = bufGet bi2 (toU64 1) in
                          match okv motive (λ _ → U64)
                            | wsome v => addi n0 (asU64 v)
                            | wnone => toU64 777))

        def fill-rev : run internal Π (rem : Nat) → Π (+ j : U64) → Π (b : Buf U32) → Buf U32 :=
          λ (rem : Nat) → λ (+ j : U64) → λ (b : Buf U32) →
            match rem motive (λ _ → Buf U32)
              | 0 => b
              | suc rem1 => fill-rev rem1 (addi j (toU64 1)) (bufSet b j (asU32 (addi j (toU64 10))))

        def sum-rev : run internal Π (rem : Nat) → Π (+ j : U64) → Π (+ acc : U32) → Π (b : Buf U32) → U32 :=
          λ (rem : Nat) → λ (+ j : U64) → λ (+ acc : U32) → λ (b : Buf U32) →
            match rem motive (λ _ → U32)
              | 0 => acc
              | suc rem1 =>
                  let (v, b1) = bufGet b j in
                  match v motive (λ _ → U32)
                    | wsome x => sum-rev rem1 (addi j (toU64 1)) (addi acc x) b1
                    | wnone => acc

        def rec-sum : run U32 :=
          withBuf U32 (toU64 5) (toU32 0) U32 (λ (b : Buf U32) →
            sum-rev 5 (toU64 0) (toU32 0) (fill-rev 5 (toU64 0) b))

        def edge-ok : evidence {edge-cases ≡ asU64 (subi (toI64 0) (toI64 7)) : U64} := refl
        def rec-ok : evidence {rec-sum ≡ toU32 60 : U32} := refl
        """)

      assert :ok = Muro.check_file(edge_p)
      assert {:ok, [_eh, ec]} = Muro.emit_c(edge_p, nif: false)

      File.write!(Path.join(dir, "edge_main.c"), """
      #include <stdint.h>
      #include "edge_rec.h"
      int main(void) {
        if (edgezdcases() != (uint64_t)(int64_t)(-7)) return 1;
        if (reczdsum() != 60) return 2;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(ec), "edge_main.c"], "edge_bin")
      assert run_bin!(dir, "edge_bin") == ""

      # 6. Muro.IR.Loop declines joining loops whose helpers touch Buf.
      loop_src = """
      data PairU32 : Type where
        mkP2 : Π (+ a : U32) → Π (+ b : U32) → PairU32

      def bump : run internal Π (+ c : U8) → Π (+ acc : U32) → U32 :=
        λ (+ c : U8) → λ (+ acc : U32) →
          withBuf U32 (toU64 1) acc U32 (λ (b : Buf U32) →
            let (v, _b1) = bufGet (bufSet b (toU64 0) (addi acc (asU32 c))) (toU64 0) in
            match v motive (λ _ → U32)
              | wsome x => x
              | wnone => toU32 0)

      def two-loops : run Π (+ s : Slice) → PairU32 :=
        λ (+ s : Slice) →
          mkP2
            (sliceFold U32 (toU32 0) (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → bump c acc) s)
            (sliceFold U32 (toU32 1) (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → bump c acc) s)
      """

      {lbook, {:ok, lfuns}} = check_and_elab(loop_src)
      looped = Muro.IR.Loop.funs(Muro.IR.Share.funs(lfuns, book: lbook), book: lbook)
      assert :ok = Muro.IR.Check.check(looped, book: lbook)
      two = Enum.find(looped, &(&1.name == "two-loops"))

      assert {:con, "PairU32", "mkP2",
              [{:loop, _, _, _, _, _, _, _, _}, {:loop, _, _, _, _, _, _, _, _}]} =
               two.body
    end

    test "branching product spec-alias DAGs stay bounded and Data ctor fields pass C IR check" do
      dag_non_buf =
        ["def D0 : spec Type := Nat"] ++
          for(i <- 1..30, do: "def D#{i} : spec Type := D#{i - 1} × D#{i - 1}") ++
          [
            "def B0 : spec Type := Buf U32",
            "def use-dag : run Π (_x : D30) → Nat := λ (_x : D30) → 0"
          ]

      dag_non_buf_src = Enum.join(dag_non_buf, "\n") <> "\n"
      {:ok, b1} = Parser.parse(dag_non_buf_src)
      book1 = Muro.Prelude.for_emit(b1)
      assert :ok == Muro.Emit.BufRefuse.prepare(book1, :go)
      assert {:ok, funs1} = Muro.IR.elaborate(book1)
      assert :none == Muro.IR.buf_alias_layout_in(book1, {:var, "D30"})
      assert {:ok, {:buf, :u32}} == Muro.IR.buf_alias_layout_in(book1, {:var, "B0"})
      assert Enum.find(funs1, &(&1.name == "use-dag")).params == [{"_x", :opaque, :affine}]

      dag_buf =
        ["def BD0 : spec Type := Buf U32"] ++
          for(i <- 1..30, do: "def BD#{i} : spec Type := BD#{i - 1} × BD#{i - 1}") ++
          ["def use-bdag : run Π (x : BD30) → Nat := λ (_x : BD30) → 0"]

      dag_buf_src = Enum.join(dag_buf, "\n") <> "\n"
      {:ok, b2} = Parser.parse(dag_buf_src)
      book2 = Muro.Prelude.for_emit(b2)
      assert {:error, "go: unsupported Buf in use-bdag"} = Muro.Emit.BufRefuse.prepare(book2, :go)

      data_ctor_src = """
      data Sign : Type where
        spos : Sign
        sneg : Sign

      data SInt : Type where
        sInt : Π (+ sg : Sign) → Π (+ mg : Nat) → SInt

      def mkS : run Π (sg : Sign) → Π (+ mg : Nat) → SInt :=
        λ (sg : Sign) → λ (+ mg : Nat) → sInt sg mg
      """

      assert :ok == check_src(data_ctor_src)
      {:ok, b3} = Parser.parse(data_ctor_src)
      book3 = Muro.Prelude.for_emit(b3)
      assert {:ok, {_h, _c}} = Muro.Emit.C.render(book3, "sign_ctor")

      # Capturing an affine Stream inside unfold could duplicate a hidden
      # existential Buf seed; Muro.Check refuses it.
      stream_cap_src = """
      def mk-buf-stream : run Π (b : Buf U32) → Stream Nat :=
        λ (b : Buf U32) →
          unfold b (λ (cur : Buf U32) →
            let (v, cur1) = bufGet cur (toU64 0) in
            (match v motive (λ _ → Nat) | wsome x => toNat x | wnone => 0,
             bufSet cur1 (toU64 0) (toU32 99)))

      def dup-stream : run Π (s : Stream Nat) → Stream (Stream Nat) :=
        λ (s : Stream Nat) → unfold 0 (λ (- _ : Nat) → (s, 0))
      """

      assert {:error, smsg} = check_src(stream_cap_src)
      assert smsg =~ "dup-stream body: cannot capture a non-Data value inside a repeated step"
    end

    test "Pair and letp unpacking refuses Buf in data fields, buffer-bearing unboxed structs, and unboxed structs from polymorphic slots" do
      dir = tmp_dir("pair_letp")

      buf_pair_cases = [
        {"wrap_pair_buf", "go",
         """
         data Wrap : Type where
           wrap : Π (p : U32 × Buf U32) → Wrap

         def go : run Π (w : Wrap) → U64 :=
           λ (w : Wrap) →
             match w motive (λ _ → U64)
               | wrap p =>
                   let (_a, b) = p in
                   let (n, _b1) = bufLen b in n
         """},
        {"wrap_pair_alias", "go",
         """
         def MyBuf : spec Type := Buf U32

         data Wrap : Type where
           wrap : Π (p : U32 × MyBuf) → Wrap

         def go : run Π (w : Wrap) → U64 :=
           λ (w : Wrap) →
             match w motive (λ _ → U64)
               | wrap p =>
                   let (_a, b) = p in
                   let (n, _b1) = bufLen b in n
         """},
        {"rowu_pair_param", "caller",
         """
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU

         def caller : run Π (p : RowU × U32) → U64 :=
           λ (p : RowU × U32) →
             let (r, _n) = p in
             match r motive (λ _ → U64)
               | mkR b => let (len, _b1) = bufLen b in len
         """},
        {"rowu_pair_alias", "caller",
         """
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU

         def PairRow : spec Type := RowU × U32

         def caller : run Π (p : PairRow) → U64 :=
           λ (p : PairRow) →
             let (r, _n) = p in
             match r motive (λ _ → U64)
               | mkR b => let (len, _b1) = bufLen b in len
         """},
        {"rowu_pair_wrap", "caller",
         """
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU

         data Wrap : Type where
           wrap : Π (p : RowU × U32) → Wrap

         def caller : run Π (w : Wrap) → U64 :=
           λ (w : Wrap) →
             match w motive (λ _ → U64)
               | wrap p =>
                   let (r, _n) = p in
                   match r motive (λ _ → U64)
                     | mkR b => let (len, _b1) = bufLen b in len
         """},
        {"box_pair_buf", "caller",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         def caller : run Π (x : Box (U32 × Buf U32)) → U64 :=
           λ (x : Box (U32 × Buf U32)) →
             match x motive (λ _ → U64)
               | box p =>
                   let (_a, b) = p in
                   let (len, _b1) = bufLen b in len
         """}
      ]

      for {tag, run_name, src} <- buf_pair_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        expected = "c:unboxed: run #{run_name}: buffer in a pair"
        {book, {:ok, funs}} = check_and_elab(src)
        assert {:error, ^expected} = Muro.IR.Rep.check(funs, book)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
      end

      unboxed_pair_cases = [
        {"box_pairu_sneaky", "sneaky",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU

         data Box (A : Type) : Type where
           box : A → Box A

         def sneaky : run Π (x : Box PairU) → PairU × U32 :=
           λ (x : Box PairU) →
             match x motive (λ _ → PairU × U32)
               | box p => (p, toU32 1)

         def caller : run Π (x : Box PairU) → U32 :=
           λ (x : Box PairU) →
             let (q, n) = sneaky x in
             match q motive (λ _ → U32)
               | mkP a _b => addi a n
         """},
        {"pairu_param", "caller",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU

         def caller : run Π (p : PairU × U32) → U32 :=
           λ (p : PairU × U32) →
             let (q, n) = p in
             match q motive (λ _ → U32)
               | mkP a _b => addi a n
         """},
        {"pairu_wrap", "caller",
         """
         unboxed data PairU : Type where
           mkP : Π (+ x : U32) → Π (+ y : U32) → PairU

         data Wrap : Type where
           wrap : Π (p : PairU × U32) → Wrap

         def caller : run Π (w : Wrap) → U32 :=
           λ (w : Wrap) →
             match w motive (λ _ → U32)
               | wrap p =>
                   let (q, n) = p in
                   match q motive (λ _ → U32)
                     | mkP a _b => addi a n
         """}
      ]

      for {tag, run_name, src} <- unboxed_pair_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        expected = "c:unboxed: run #{run_name}: unboxed value in a pair"
        {book, {:ok, funs}} = check_and_elab(src)
        assert {:error, ^expected} = Muro.IR.Rep.check(funs, book)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
      end

      # Box (PairU x U32) unpacked and returned or bound as PairU is refused at the slot guard.
      for {tag, ret_ty, body_expr} <- [
            {"box_pairu_ret", "PairU", "q"},
            {"box_pairu_let_match", "U32",
             "(λ (r : PairU) → match r motive (λ _ → U32) | mkP a _b => a) q"}
          ] do
        bp_src = """
        unboxed data PairU : Type where
          mkP : Π (+ x : U32) → Π (+ y : U32) → PairU

        data Box (A : Type) : Type where
          box : A → Box A

        def caller : run Π (x : Box (PairU × U32)) → #{ret_ty} :=
          λ (x : Box (PairU × U32)) →
            match x motive (λ _ → #{ret_ty})
              | box p =>
                  let (q, _n) = p in
                  #{body_expr}
        """

        bp_path = write_muro!(dir, "#{tag}.muro", bp_src)
        assert :ok = Muro.check_file(bp_path)

        assert {:error, "c:unboxed: run caller: unboxed value in a polymorphic slot"} =
                 Muro.emit_c(bp_path, nif: false)
      end

      # Boxed wrapper holding a Buf in a Pair stays a pointer and compiles cleanly.
      boxed_pair_path =
        write_muro!(dir, "boxed_pair_buf.muro", """
        data BoxRow : Type where
          mkBR : Π (b : Buf U32) → BoxRow

        def wrapBR : run internal Π (b : Buf U32) → BoxRow :=
          λ (b : Buf U32) → mkBR b

        def go : run U64 :=
          withBuf U32 (toU64 4) (toU32 7) U64 (λ (b : Buf U32) →
            let (r, n) = (wrapBR b, toU64 2) in
            match r motive (λ _ → U64)
              | mkBR b2 => let (len, _b3) = bufLen b2 in addi len n)
        """)

      assert :ok = Muro.check_file(boxed_pair_path)
      assert {:ok, [_bh, bc]} = Muro.emit_c(boxed_pair_path, nif: false)

      File.write!(Path.join(dir, "boxed_pair_main.c"), """
      #include <stdint.h>
      #include "boxed_pair_buf.h"
      int main(void) {
        if (go() != 6) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(bc), "boxed_pair_main.c"], "boxed_pair_bin")
      assert run_bin!(dir, "boxed_pair_bin") == ""
    end

    test "data Opt of Buf unfolds spec aliases, handles graded zero, and emits nested Opt typedefs in dependency order" do
      dir = tmp_dir("opt_alias")

      refused_cases = [
        {"opt_mybuf", "c:unboxed: type BadOpt: Opt of buffer",
         """
         def MyBuf : spec Type := Buf U32

         data BadOpt : Type where
           mk : Π (x : Opt MyBuf) → BadOpt

         def ok : run Nat := 0
         """},
        {"optbuf_alias", "c:unboxed: type BadOpt: Opt of buffer",
         """
         def OptBuf : spec Type := Opt (Buf U32)

         data BadOpt : Type where
           mk : Π (x : OptBuf) → BadOpt

         def ok : run Nat := 0
         """},
        {"opt_opt_mybuf", "c:unboxed: type BadOpt: Opt of buffer",
         """
         def MyBuf : spec Type := Buf U32

         data BadOpt : Type where
           mk : Π (x : Opt (Opt MyBuf)) → BadOpt

         def ok : run Nat := 0
         """},
        {"opt_myrow", "c:unboxed: type BadOpt: Opt of unboxed data",
         """
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU

         def MyRow : spec Type := RowU

         data BadOpt : Type where
           mk : Π (x : Opt MyRow) → BadOpt

         def ok : run Nat := 0
         """}
      ]

      for {tag, expected, src} <- refused_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        {book, {:ok, funs}} = check_and_elab(src)
        assert {:error, ^expected} = Muro.IR.Rep.check(funs, book)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
      end

      # Graded (0, 0) erased Opt (Buf U32) field is skipped by Rep.check on the
      # unerased book (matching Grade.kernel_qty), while an erased -x field is
      # also accepted and compiled cleanly through Muro.emit_c.
      graded_zero_src = """
      data OkOpt : Type where
        mk : Π (x : (0, 0) Opt (Buf U32)) → Π (+ n : U32) → OkOpt

      def ok : run Nat := 0
      """

      {gbook, {:ok, gfuns}} = check_and_elab(graded_zero_src)
      assert :ok = Muro.IR.Rep.check(gfuns, gbook)

      erased_opt_path =
        write_muro!(dir, "erased_opt.muro", """
        data OkOpt : Type where
          mk : Π (-x : Opt (Buf U32)) → Π (+ n : U32) → OkOpt

        def ok : run U32 := toU32 7
        """)

      assert :ok = Muro.check_file(erased_opt_path)
      assert {:ok, [eh, ec]} = Muro.emit_c(erased_opt_path, nif: false)
      refute File.read!(eh) =~ "opt_buf"
      assert :ok = cc!(dir, ["-c", Path.basename(ec)], "erased_opt.o")

      # Valid nested Opt (Opt U32) emits inner typedef before outer typedef.
      nested_u32_path =
        write_muro!(dir, "nested_opt_u32.muro", """
        data WrapOpt : Type where
          mk : Π (x : Opt (Opt U32)) → WrapOpt

        def ok : run U32 := toU32 1
        """)

      assert :ok = Muro.check_file(nested_u32_path)
      assert {:ok, [_nh, nc]} = Muro.emit_c(nested_u32_path, nif: false)
      assert :ok = cc!(dir, ["-c", Path.basename(nc)], "nested_opt_u32.o")
    end

    test "MBI refuses Buf-bearing data types and Asm names Buf on Box (Buf U32)" do
      dir = tmp_dir("mbi_asm")

      wrap_path =
        write_muro!(dir, "wrap_only.muro", """
        data Wrap : Type where
          wrap : Π (b : Buf U32) → Wrap

        def idWrap : run Π (w : Wrap) → Wrap := λ (w : Wrap) → w
        """)

      assert :ok = Muro.check_file(wrap_path)
      assert {:error, "mbi:buf in idWrap"} = Muro.emit_mbi(wrap_path)
      refute File.exists?(Path.join(dir, "wrap_only.mbi"))
      assert {:error, "asm:scope: run idWrap: Buf"} = Muro.emit_asm(wrap_path)

      trans_path =
        write_muro!(dir, "trans_wrap.muro", """
        def MyBuf : spec Type := Buf U32

        data Inner : Type where
          mkI : Π (b : MyBuf) → Inner

        def MyInner : spec Type := Inner

        data Outer : Type where
          mkO : Π (i : MyInner) → Outer

        def idOuter : run Π (o : Outer) → Outer := λ (o : Outer) → o
        """)

      assert :ok = Muro.check_file(trans_path)
      assert {:error, "mbi:buf in idOuter"} = Muro.emit_mbi(trans_path)
      refute File.exists?(Path.join(dir, "trans_wrap.mbi"))
      assert {:error, "asm:scope: run idOuter: Buf"} = Muro.emit_asm(trans_path)

      # Local type parameter shadowing a Buf-bearing data type is not falsely refused as buf.
      shadow_path =
        write_muro!(dir, "shadow_wrap.muro", """
        data Wrap : Type where
          wrap : Π (b : Buf U32) → Wrap

        def id : run Π (-Wrap : Type) → Π (x : Wrap) → Wrap :=
          λ (-Wrap : Type) → λ (x : Wrap) → x

        def ok : run Nat := id Nat 0
        """)

      assert :ok = Muro.check_file(shadow_path)
      assert {:error, msg} = Muro.emit_mbi(shadow_path)
      refute msg =~ "mbi:buf"

      # Asm names Buf on Box (Buf U32) both strictly and with skip_unsupported.
      box_buf_path =
        write_muro!(dir, "box_buf.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def idBoxBuf : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
          λ (x : Box (Buf U32)) → x
        """)

      assert :ok = Muro.check_file(box_buf_path)
      assert {:error, "asm:scope: run idBoxBuf: Buf"} = Muro.emit_asm(box_buf_path)
      assert Muro.Emit.AsmScope.layout({:data, "Box", [{:buf, :u32}]}) == "Buf"
      assert Muro.Emit.AsmScope.layout_name({:data, "Box", [{:buf, :u32}]}) == "Buf"

      box_skip_path =
        write_muro!(dir, "box_buf_skip.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def plain : run Nat := 0

        def idBoxBuf : run Π (x : Box (Buf U32)) → Box (Buf U32) :=
          λ (x : Box (Buf U32)) → x
        """)

      assert :ok = Muro.check_file(box_skip_path)
      assert {:ok, [asm_s]} = Muro.emit_asm(box_skip_path, skip_unsupported: true)
      asm_text = File.read!(asm_s)
      assert asm_text =~ "plain"
      assert asm_text =~ "asm:scope: run idBoxBuf: Buf"
    end

    test "check_step_captures accepts graded reusable captures while still refusing non-reusable and Buf captures" do
      ok_graded_2 = """
      def use-g2 : run Π (f : (2, 0) (Π (+ x : U32) → U32)) → Π (+ s : Slice) → U32 :=
        λ (f : (2, 0) (Π (+ x : U32) → U32)) → λ (+ s : Slice) →
          addi (f (toU32 1))
            (sliceFold U32 (toU32 0)
              (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → addi acc (f (asU32 c)))
              s)
      """

      assert :ok = check_src(ok_graded_2)

      ok_graded_w = """
      def use-gw : run Π (f : (ω, 0) (Π (+ x : U32) → U32)) → Π (+ s : Slice) → U32 :=
        λ (f : (ω, 0) (Π (+ x : U32) → U32)) → λ (+ s : Slice) →
          sliceFold U32 (toU32 0)
            (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → addi acc (f (asU32 c)))
            s
      """

      assert :ok = check_src(ok_graded_w)

      # Linear (1, 0) and affine ([0, 1], 0) function captures stay refused.
      bad_g1 = """
      def bad-g1 : run Π (f : (1, 0) (Π (+ x : U32) → U32)) → Π (+ s : Slice) → U32 :=
        λ (f : (1, 0) (Π (+ x : U32) → U32)) → λ (+ s : Slice) →
          sliceFold U32 (toU32 0)
            (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → addi acc (f (asU32 c)))
            s
      """

      assert {:error, msg1} = check_src(bad_g1)
      assert msg1 =~ "cannot capture a non-Data value inside a repeated step"

      # Passing a Buf-capturing closure to a (2, 0)-graded function stays refused.
      bad_buf_g2 = """
      def use-g2 : run Π (f : (2, 0) (Π (+ x : U32) → U32)) → Π (+ s : Slice) → U32 :=
        λ (f : (2, 0) (Π (+ x : U32) → U32)) → λ (+ s : Slice) →
          addi (f (toU32 1))
            (sliceFold U32 (toU32 0)
              (λ (c : U8) → λ (_ : Slice) → λ (acc : U32) → addi acc (f (asU32 c)))
              s)

      def leak : run U32 :=
        withBuf U32 (toU64 2) (toU32 1) U32 (λ (b : Buf U32) →
          use-g2 (λ (+ x : U32) →
            let (n, _b1) = bufLen b in addi x (asU32 n)) b"ab")
      """

      assert {:error, msg2} = check_src(bad_buf_g2)
      assert msg2 =~ "reusable"
    end

    test "examples/grades.muro and graded reusable runs emit valid C that compiles and runs" do
      dir = tmp_dir("grades_c")

      assert Muro.Grade.erase({:grade, :w, 0}) == :reuse
      assert Muro.Grade.erase({:grade, 2, 0}) == :reuse
      assert Muro.Grade.erase({:grade, {:iv, 0, 2}, 0}) == :reuse
      assert Muro.Grade.erase({:grade, 1, 0}) == :affine
      assert Muro.Grade.erase({:grade, {:iv, 0, 1}, 0}) == :affine
      assert Muro.Grade.erase({:grade, 0, 0}) == :affine

      grades_copy = Path.join(dir, "grades.muro")
      File.write!(grades_copy, File.read!("examples/grades.muro"))
      assert :ok = Muro.check_file(grades_copy)
      assert {:ok, [_gh, gc]} = Muro.emit_c(grades_copy, nif: false)

      File.write!(Path.join(dir, "grades_main.c"), """
      #include <stdint.h>
      #include "grades.h"
      int main(void) {
        if (once(7) != 7) return 1;
        if (many(21) != 42) return 2;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(gc), "grades_main.c"], "grades_bin")
      assert run_bin!(dir, "grades_bin") == ""

      graded_words_path =
        write_muro!(dir, "graded_words.muro", """
        data GBox : Type where
          mkGB : Π (n : (ω, 0) U32) → GBox

        unboxed data GUnbox : Type where
          mkGU : Π (n : (ω, 0) U32) → GUnbox

        def manyW : run Π (n : (ω, 0) U32) → U32 :=
          λ (n : (ω, 0) U32) → addi n n

        def twiceW : run Π (n : (2, 0) U32) → U32 :=
          λ (n : (2, 0) U32) → addi n n

        def up2W : run Π (n : ([0, 2], 0) U32) → U32 :=
          λ (n : ([0, 2], 0) U32) → addi n n

        def fromBox : run Π (g : GBox) → U32 :=
          λ (g : GBox) → match g motive (λ _ → U32) | mkGB n => addi n n

        def fromUnbox : run Π (g : GUnbox) → U32 :=
          λ (g : GUnbox) →
            match g motive (λ _ → U32)
              | mkGU n => (λ (k : (2, 0) U32) → addi k k) (addi n n)

        def runAll : run U32 :=
          addi (manyW (toU32 3))
            (addi (twiceW (toU32 4))
              (addi (up2W (toU32 5))
                (addi (fromBox (mkGB (toU32 6))) (fromUnbox (mkGU (toU32 2))))))
        """)

      assert :ok = Muro.check_file(graded_words_path)
      assert {:ok, [_wh, wc]} = Muro.emit_c(graded_words_path, nif: false)

      File.write!(Path.join(dir, "graded_words_main.c"), """
      #include <stdint.h>
      #include "graded_words.h"
      int main(void) {
        if (runAll() != 44u) return 1;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(wc), "graded_words_main.c"], "graded_words_bin")
      assert run_bin!(dir, "graded_words_bin") == ""
    end

    test "spec-aliased Buf-bearing unboxed, boxed, and Opt data fields compile and run in C" do
      dir = tmp_dir("alias_fields_c")

      src = """
      unboxed data RowU : Type where
        mkR : Π (b : Buf U32) → RowU

      unboxed data OuterU : Type where
        mkO : Π (r : RowU) → OuterU

      data WrapB : Type where
        mkWB : Π (b : Buf U32) → WrapB

      data Box (A : Type) : Type where
        box : A → Box A

      def IdT : spec Π (A : Type) → Type := λ (A : Type) → A
      def MyRow : spec Type := RowU
      def MyRow2 : spec Type := MyRow
      def MyOuter : spec Type := OuterU
      def MyWrapB : spec Type := WrapB
      def OptWrap : spec Type := Opt WrapB
      def OptBoxBuf : spec Type := Opt (Box (Buf U32))

      data WMyRow : Type where
        mkWMR : Π (r : MyRow) → WMyRow

      data WIdRow : Type where
        mkWIR : Π (r : IdT RowU) → WIdRow

      data WMyOuter : Type where
        mkWMO : Π (o : MyOuter) → WMyOuter

      data WMyWrap : Type where
        mkWMW : Π (w : MyWrapB) → WMyWrap

      data WIdWrap : Type where
        mkWIW : Π (w : IdT WrapB) → WIdWrap

      data WChain : Type where
        mkWC : Π (r : MyRow2) → Π (w : IdT WrapB) → WChain

      data HoldOptW : Type where
        mkHOW : Π (o : OptWrap) → HoldOptW

      data HoldOptBB : Type where
        mkHOBB : Π (o : OptBoxBuf) → HoldOptBB

      def useRow : run internal Π (r : RowU) → U64 :=
        λ (r : RowU) → match r motive (λ _ → U64) | mkR b => let (n, _b1) = bufLen b in n

      def useWrap : run internal Π (w : WrapB) → U64 :=
        λ (w : WrapB) → match w motive (λ _ → U64) | mkWB b => let (n, _b1) = bufLen b in n

      def readMyRow : run internal Π (w : WMyRow) → U64 :=
        λ (w : WMyRow) →
          match w motive (λ _ → U64)
            | mkWMR r => match r motive (λ _ → U64) | mkR b => let (n, _b1) = bufLen b in n

      def passMyRow : run internal Π (w : WMyRow) → U64 :=
        λ (w : WMyRow) → match w motive (λ _ → U64) | mkWMR r => useRow r

      def readIdRow : run internal Π (w : WIdRow) → U64 :=
        λ (w : WIdRow) → match w motive (λ _ → U64) | mkWIR r => useRow r

      def readMyOuter : run internal Π (w : WMyOuter) → U64 :=
        λ (w : WMyOuter) →
          match w motive (λ _ → U64)
            | mkWMO o => match o motive (λ _ → U64) | mkO r => useRow r

      def readMyWrap : run internal Π (w : WMyWrap) → U64 :=
        λ (w : WMyWrap) → match w motive (λ _ → U64) | mkWMW x => useWrap x

      def readIdWrap : run internal Π (w : WIdWrap) → U64 :=
        λ (w : WIdWrap) → match w motive (λ _ → U64) | mkWIW x => useWrap x

      def readChain : run internal Π (c : WChain) → U64 :=
        λ (c : WChain) → match c motive (λ _ → U64) | mkWC r w => addi (useRow r) (useWrap w)

      def wrapOptW : run internal Π (o : Opt WrapB) → HoldOptW :=
        λ (o : Opt WrapB) → mkHOW o

      def wrapOptBB : run internal Π (o : Opt (Box (Buf U32))) → HoldOptBB :=
        λ (o : Opt (Box (Buf U32))) → mkHOBB o

      def roundOptW : run Π (o : Opt WrapB) → Opt WrapB :=
        λ (o : Opt WrapB) →
          match wrapOptW o motive (λ _ → Opt WrapB) | mkHOW o1 => o1

      def roundOptBB : run Π (o : Opt (Box (Buf U32))) → Opt (Box (Buf U32)) :=
        λ (o : Opt (Box (Buf U32))) →
          match wrapOptBB o motive (λ _ → Opt (Box (Buf U32))) | mkHOBB o1 => o1

      def runAliasFields : run U64 :=
        addi
          (withBuf U32 (toU64 3) (toU32 1) U64 (λ (b : Buf U32) → readMyRow (mkWMR (mkR b))))
          (addi
            (withBuf U32 (toU64 4) (toU32 1) U64 (λ (b : Buf U32) → passMyRow (mkWMR (mkR b))))
            (addi
              (withBuf U32 (toU64 5) (toU32 1) U64 (λ (b : Buf U32) → readIdRow (mkWIR (mkR b))))
              (addi
                (withBuf U32 (toU64 6) (toU32 1) U64 (λ (b : Buf U32) → readMyOuter (mkWMO (mkO (mkR b)))))
                (addi
                  (withBuf U32 (toU64 7) (toU32 1) U64 (λ (b : Buf U32) → readMyWrap (mkWMW (mkWB b))))
                  (addi
                    (withBuf U32 (toU64 8) (toU32 1) U64 (λ (b : Buf U32) → readIdWrap (mkWIW (mkWB b))))
                    (withBuf U32 (toU64 2) (toU32 1) U64 (λ (b1 : Buf U32) →
                      withBuf U32 (toU64 9) (toU32 1) U64 (λ (b2 : Buf U32) →
                        readChain (mkWC (mkR b1) (mkWB b2))))))))))
      """

      path = write_muro!(dir, "alias_fields.muro", src)
      assert :ok = Muro.check_file(path)
      assert {:ok, [h_path, c_path]} = Muro.emit_c(path, nif: false)
      header = File.read!(h_path)
      assert header =~ "RowU muro__f_0;"
      assert header =~ "OuterU muro__f_0;"
      assert header =~ "WrapB *muro__f_0;"
      assert header =~ "muro__opt_d_WrapB muro__f_0;"
      assert header =~ "muro__opt_d_Box muro__f_0;"

      File.write!(Path.join(dir, "alias_fields_main.c"), """
      #include <stdint.h>
      #include "alias_fields.h"
      int main(void) {
        if (runAliasFields() != 44u) return 1;
        muro__opt_d_WrapB ow = {0, 0};
        if (roundOptW(ow).tag != 0) return 2;
        muro__opt_d_Box ob = {0, 0};
        if (roundOptBB(ob).tag != 0) return 3;
        return 0;
      }
      """)

      assert :ok = cc!(dir, [Path.basename(c_path), "alias_fields_main.c"], "alias_fields_bin")
      assert run_bin!(dir, "alias_fields_bin") == ""
    end

    test "prefixed 3-tuple Opt data typedefs omit shared header guards and coexist for distinct data" do
      dir = tmp_dir("prefix_opt_3tuple")

      same_box_src = """
      data Box (A : Type) : Type where
        box : A → Box A

      def go : run Π (x : Opt (Box (Buf U32))) → U32 :=
        λ (_x : Opt (Box (Buf U32))) → toU32 0
      """

      pa = write_muro!(dir, "a_box.muro", same_box_src)
      pb = write_muro!(dir, "b_box.muro", same_box_src)
      assert :ok = Muro.check_file(pa)
      assert :ok = Muro.check_file(pb)
      assert {:ok, [ha, _ca]} = Muro.emit_c(pa, nif: false, c_prefix: "a_")
      assert {:ok, [hb, _cb]} = Muro.emit_c(pb, nif: false, c_prefix: "b_")
      header_a = File.read!(ha)
      header_b = File.read!(hb)
      refute header_a =~ "#ifndef MURO__OPT_D_BOX"
      refute header_b =~ "#ifndef MURO__OPT_D_BOX"

      both_c = Path.join(dir, "both_same.c")

      File.write!(both_c, """
      #include "a_box.h"
      #include "b_box.h"
      int ok(void) { return 0; }
      """)

      {out, status} =
        System.cmd(
          "cc",
          ["-Wall", "-Wextra", "-Werror", "-std=c11", "-c", "both_same.c", "-o", "both_same.o"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert status != 0
      assert out =~ "redefinition"

      # Distinct data names with different prefixes coexist cleanly in one translation unit.
      dist_a =
        write_muro!(dir, "dist_a.muro", """
        data BoxA (A : Type) : Type where
          boxA : A → BoxA A

        def go : run Π (x : Opt (BoxA (Buf U32))) → U32 :=
          λ (_x : Opt (BoxA (Buf U32))) → toU32 0
        """)

      dist_b =
        write_muro!(dir, "dist_b.muro", """
        data BoxB (A : Type) : Type where
          boxB : A → BoxB A

        def go : run Π (x : Opt (BoxB (Buf U32))) → U32 :=
          λ (_x : Opt (BoxB (Buf U32))) → toU32 1
        """)

      assert :ok = Muro.check_file(dist_a)
      assert :ok = Muro.check_file(dist_b)
      assert {:ok, [_hda, cda]} = Muro.emit_c(dist_a, nif: false, c_prefix: "da_")
      assert {:ok, [_hdb, cdb]} = Muro.emit_c(dist_b, nif: false, c_prefix: "db_")

      File.write!(Path.join(dir, "both_dist.c"), """
      #include "dist_a.h"
      #include "dist_b.h"
      int main(void) {
        muro__opt_d_BoxA a = {0, 0};
        muro__opt_d_BoxB b = {0, 0};
        if (da_go(a) != 0u) return 1;
        if (db_go(b) != 1u) return 2;
        return 0;
      }
      """)

      assert :ok =
               cc!(
                 dir,
                 [Path.basename(cda), Path.basename(cdb), "both_dist.c"],
                 "both_dist_bin"
               )

      assert run_bin!(dir, "both_dist_bin") == ""
    end

    test "matrix coverage: stream aliases, nu streams, 3-tuple Rep, BufRefuse indices, partial/applied generic aliases, Opt in slots/pairs, and pair unpacking" do
      dir = tmp_dir("buf_matrix_reg")

      # Nit 1: spec aliases to Stream and raw nu streams carrying Buf are refused as buffer in a stream.
      stream_alias_cases = [
        {"my_stream_buf", "c:unboxed: run go: buffer in a stream",
         """
         def MyStream : spec Type := Stream (Buf U32)
         def go : run Π (s : MyStream) → U32 := λ (_s : MyStream) → toU32 0
         """},
        {"my_stream_row", "c:unboxed: run go: buffer in a stream",
         """
         unboxed data RowU : Type where
           mkR : Π (b : Buf U32) → RowU
         def MyStream : spec Type := Stream RowU
         def go : run Π (s : MyStream) → U32 := λ (_s : MyStream) → toU32 0
         """},
        {"box_stream_buf", "c:unboxed: run go: buffer in a stream",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         def go : run Π (x : Box (Stream (Buf U32))) → U32 :=
           λ (_x : Box (Stream (Buf U32))) → toU32 0
         """}
      ]

      for {tag, expected, src} <- stream_alias_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
      end

      # Raw {:nu, x, {:prod, a, {:var, x}}} spec alias unfolds in IR.buf_alias_layout_in and refuses in C.
      nu_book = [
        %{
          name: "MyNuBuf",
          mode: :spec,
          type: :typ,
          body: {:nu, "S", {:prod, {:bufty, {:word, {:ty, :u32}, []}}, {:var, "S"}}}
        },
        %{
          name: "go",
          mode: :run,
          export: true,
          type: {:pi, :affine, {:var, "MyNuBuf"}, "s", {:word, {:ty, :u32}, []}},
          body: {:lam, :affine, {:var, "MyNuBuf"}, "s", {:word, {:lit, :u32, 0}, []}}
        }
      ]

      assert Muro.IR.buf_alias_layout_in(nu_book, {:var, "MyNuBuf"}) ==
               {:ok, {:stream, {:buf, :u32}}}

      assert Muro.Emit.C.prepare(nu_book, "nu_buf") ==
               {:error, "c:unboxed: run go: buffer in a stream"}

      # Ignored MyStreamBuf data field still declares muro__stream typedef and compiles cleanly.
      hold_msb_path =
        write_muro!(dir, "hold_msb.muro", """
        def MyStreamBuf : spec Type := Stream (Buf U32)
        data HoldMSB : Type where
          mkHMSB : Π (s : MyStreamBuf) → HoldMSB
        def go : run Π (h : HoldMSB) → U32 :=
          λ (h : HoldMSB) → match h motive (λ _ → U32) | mkHMSB _s => toU32 0
        """)

      assert :ok = Muro.check_file(hold_msb_path)
      assert {:ok, [h_msb, c_msb]} = Muro.emit_c(hold_msb_path, nif: false)
      assert File.read!(h_msb) =~ "typedef struct muro__stream muro__stream;"
      assert :ok = cc!(dir, ["-c", Path.basename(c_msb)], "hold_msb.o")

      # Nit 2: Rep.unboxed_payload? recognizes 3-tuple {:data, name, args}.
      unboxed_book = [
        %{
          kind: :data,
          name: "RowU",
          unboxed: true,
          params: [],
          indices: [],
          ctors: [
            %{
              name: "mkR",
              type: {:pi, :affine, {:bufty, {:word, {:ty, :u32}, []}}, "b", {:var, "RowU"}}
            }
          ]
        }
      ]

      fun_3tuple = %{
        name: "go",
        export: true,
        params: [{"x", {:opt, {:data, "RowU", [{:buf, :u32}]}}, :affine}],
        ret: :u32,
        body: {:wrd, :u32, {:lit, :u32, 0}, []}
      }

      assert {:error, "c:unboxed: run go: Opt of unboxed data"} =
               Muro.IR.Rep.check([fun_3tuple], unboxed_book)

      # Nit 3: BufRefuse.offender checks data indices (both direct Buf and spec aliases).
      idx_direct = [
        %{
          kind: :data,
          name: "IdxBuf",
          params: [],
          indices: [{:affine, "b", {:bufty, {:word, {:ty, :u32}, []}}}],
          ctors: []
        }
      ]

      idx_alias = [
        %{name: "MyBuf", mode: :spec, type: :typ, body: {:bufty, {:word, {:ty, :u32}, []}}},
        %{
          kind: :data,
          name: "IdxAlias",
          params: [],
          indices: [{:affine, "b", {:var, "MyBuf"}}],
          ctors: []
        }
      ]

      assert Muro.Emit.BufRefuse.offender(idx_direct) == "IdxBuf"

      assert Muro.Emit.BufRefuse.prepare(idx_direct, :rust) ==
               {:error, "c:unsupported: run IdxBuf: Buf"}

      assert Muro.Emit.BufRefuse.offender(idx_alias) == "IdxAlias"

      assert Muro.Emit.BufRefuse.prepare(idx_alias, :go) ==
               {:error, "go: unsupported Buf in IdxAlias"}

      # Applied spec alias inside polymorphic constructor field (AliasBox) and partial generic alias (LeftBuf).
      generic_refusal_cases = [
        {"aliasbox_rebox", "c:unboxed: run go: buffer in a polymorphic slot",
         """
         def IdT : spec Π (A : Type) → Type := λ (A : Type) → A
         data AliasBox (A : Type) : Type where
           abox : IdT A → AliasBox A
         def go : run Π (x : AliasBox (Buf U32)) → AliasBox (Buf U32) :=
           λ (x : AliasBox (Buf U32)) →
             match x motive (λ _ → AliasBox (Buf U32)) | abox b => abox b
         """},
        {"aliasbox_nested_rebox", "c:unboxed: run go: buffer in a polymorphic slot",
         """
         def IdT : spec Π (A : Type) → Type := λ (A : Type) → A
         data Box (A : Type) : Type where
           box : A → Box A
         data AliasBox (A : Type) : Type where
           abox : IdT A → AliasBox A
         def go : run Π (x : AliasBox (Box (Buf U32))) → Box (Buf U32) :=
           λ (x : AliasBox (Box (Buf U32))) →
             match x motive (λ _ → Box (Buf U32))
               | abox inner => match inner motive (λ _ → Box (Buf U32)) | box b => box b
         """},
        {"leftbuf_rebox", "c:unboxed: run go: buffer in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B
         def LeftBuf : spec Π (B : Type) → Type := TwoBox (Buf U32)
         def go : run Π (x : LeftBuf (Buf U8)) → Box (Buf U8) :=
           λ (x : LeftBuf (Buf U8)) →
             match x motive (λ _ → Box (Buf U8)) | tbox _b1 b2 => box b2
         """},
        {"leftbuf_opt_buf", "c:unboxed: run go: Opt of buffer",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B
         def LeftBuf : spec Π (B : Type) → Type := TwoBox (Buf U32)
         def go : run Π (x : LeftBuf (Opt (Buf U8))) → U32 :=
           λ (_x : LeftBuf (Opt (Buf U8))) → toU32 0
         """}
      ]

      for {tag, expected, src} <- generic_refusal_cases do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
      end

      monomorphic_opt_cases = [
        {"box_opt_wrap_pack",
         """
         data WrapB : Type where
           mkWB : Π (b : Buf U32) → WrapB
         data Box (A : Type) : Type where
           box : A → Box A
         def mk : run internal Π (o : Opt WrapB) → Box (Opt WrapB) :=
           λ (o : Opt WrapB) → box o
         """},
        {"box_opt_wrap_unpack",
         """
         data WrapB : Type where
           mkWB : Π (b : Buf U32) → WrapB
         data Box (A : Type) : Type where
           box : A → Box A
         def go : run Π (x : Box (Opt WrapB)) → Opt WrapB :=
           λ (x : Box (Opt WrapB)) → match x motive (λ _ → Opt WrapB) | box o => o
         """},
        {"pair_opt_wrap_pack",
         """
         data WrapB : Type where
           mkWB : Π (b : Buf U32) → WrapB
         def mk : run internal Π (o : Opt WrapB) → Opt WrapB × U32 :=
           λ (o : Opt WrapB) → (o, toU32 1)
         """},
        {"pair_opt_wrap_unpack",
         """
         data WrapB : Type where
           mkWB : Π (b : Buf U32) → WrapB
         def go : run Π (p : Opt WrapB × U32) → Opt WrapB :=
           λ (p : Opt WrapB × U32) → let (o, _n) = p in o
         """},
        {"withbuf_opt_alias_norm",
         """
         def MyElem : spec Type := U32
         def go : run Π (+ n : U64) → Opt MyElem :=
           λ (+ n : U64) →
             withBuf MyElem n (toU32 9) (Opt MyElem)
               (λ (b : Buf MyElem) → let (v, _b1) = bufGet b (toU64 0) in v)
         """}
      ]

      for {tag, src} <- monomorphic_opt_cases,
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        p = write_muro!(dir, "#{tag}_#{mode}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [_hp, cp]} = Muro.emit_c(p, opts)
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}_#{mode}.o")
      end

      # Unpacking a boxed Buf-wrapper pair without constructing a pair compiles cleanly under -Werror.
      pair_unpack_path =
        write_muro!(dir, "pair_unpack_only.muro", """
        data WrapB : Type where
          mkWB : Π (b : Buf U32) → WrapB

        def MyPairWrap : spec Type := WrapB × U32

        def go : run Π (p : MyPairWrap) → U64 :=
          λ (p : MyPairWrap) →
            let (w, _n) = p in
            match w motive (λ _ → U64) | mkWB b => let (len, _b1) = bufLen b in len
        """)

      assert :ok = Muro.check_file(pair_unpack_path)
      assert {:ok, [_ph, pc]} = Muro.emit_c(pair_unpack_path, nif: false)
      assert :ok = cc!(dir, ["-c", Path.basename(pc)], "pair_unpack_only.o")
    end

    test "Opt typedef deduplication, encoding, guards, and header deps under c_prefix and unprefixed C" do
      dir = tmp_dir("opt_dedupe_prefix")

      # (a) Opt (Box (Buf U32)) + Opt (Box U32) in run params and data fields, prefixed and unprefixed.
      box_mix_src = """
      data Box (A : Type) : Type where
        box : A → Box A

      data Hold : Type where
        mkH : Π (x : Opt (Box (Buf U32))) → Π (y : Opt (Box U32)) → Hold

      def go : run Π (x : Opt (Box (Buf U32))) → Π (y : Opt (Box U32)) → U32 :=
        λ (_x : Opt (Box (Buf U32))) →
          λ (y : Opt (Box U32)) →
            match y motive (λ _ → U32)
              | wsome _ => toU32 2
              | wnone => toU32 0

      def roundBuf : run Π (x : Opt (Box (Buf U32))) → Opt (Box (Buf U32)) :=
        λ (x : Opt (Box (Buf U32))) → x

      def useH : run Π (h : Hold) → U32 :=
        λ (h : Hold) →
          match h motive (λ _ → U32)
            | mkH x y => go x y
      """

      for {tag, opts} <- [
            {"box_mix_pref", [nif: false, c_prefix: "a_"]},
            {"box_mix_plain", [nif: false]}
          ] do
        p = write_muro!(dir, "#{tag}.muro", box_mix_src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, opts)
        header = File.read!(hp)
        assert length(Regex.scan(~r/struct muro__opt_d_Box \{/, header)) == 1
        refute header =~ "#ifndef MURO__OPT_D_BOX"
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}.o")
      end

      # (b) Two buffer element kinds and nested Box under c_prefix:.
      for {tag, src, struct_pat} <- [
            {"box_buf32_buf8",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Opt (Box (Buf U32))) → Π (y : Opt (Box (Buf U8))) → U32 :=
               λ (_x : Opt (Box (Buf U32))) → λ (_y : Opt (Box (Buf U8))) → toU32 0
             """, ~r/struct muro__opt_d_Box \{/},
            {"box_nested_box",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Opt (Box (Box (Buf U32)))) → Π (y : Opt (Box U32)) → U32 :=
               λ (_x : Opt (Box (Box (Buf U32)))) → λ (_y : Opt (Box U32)) → toU32 0
             """, ~r/struct muro__opt_d_Box \{/},
            {"opt_opt_box",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Opt (Opt (Box (Buf U32)))) → Π (y : Opt (Opt (Box U32))) → U32 :=
               λ (_x : Opt (Opt (Box (Buf U32)))) → λ (_y : Opt (Opt (Box U32))) → toU32 0
             """, ~r/struct muro__opt_opt_d_Box \{/},
            {"opt_pair_box",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Opt (Box (Buf U32) × U32)) → Π (y : Opt (Box U32 × U32)) → U32 :=
               λ (_x : Opt (Box (Buf U32) × U32)) → λ (_y : Opt (Box U32 × U32)) → toU32 0
             """, ~r/struct muro__opt_pair_d_Box_u32 \{/}
          ] do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, nif: false, c_prefix: "a_")
        header = File.read!(hp)
        assert length(Regex.scan(struct_pat, header)) == 1
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}.o")
      end

      # Runtime check on prefixed combined Opt (Box (Buf U32)) + Opt (Box U32).
      File.write!(Path.join(dir, "box_mix_main.c"), """
      #include <stdint.h>
      #include "box_mix_pref.h"
      int main(void) {
        muro__opt_d_Box x = {0, 0};
        muro__opt_d_Box y = {1, 0};
        if (a_go(x, x) != 0u) return 1;
        if (a_go(x, y) != 2u) return 2;
        if (a_roundBuf(x).tag != 0) return 3;
        return 0;
      }
      """)

      assert :ok = cc!(dir, ["box_mix_pref.c", "box_mix_main.c"], "box_mix_bin")
      assert run_bin!(dir, "box_mix_bin") == ""

      # Invalid payloads in the same book are still refused before typedef deduplication.
      bad_combo_src = """
      data Box (A : Type) : Type where
        box : A → Box A

      def go : run Π (x : Opt (Box U32)) → Π (y : Opt (Box (Buf U32))) → Π (z : Opt (Buf U8)) → U32 :=
        λ (_x : Opt (Box U32)) → λ (_y : Opt (Box (Buf U32))) → λ (_z : Opt (Buf U8)) → toU32 0
      """

      bad_p = write_muro!(dir, "bad_combo.muro", bad_combo_src)
      assert :ok = Muro.check_file(bad_p)

      assert {:error, "c:unboxed: run go: Opt of buffer"} =
               Muro.emit_c(bad_p, nif: false, c_prefix: "a_")

      # Case-different data names in one unprefixed book and across two unprefixed headers
      # do not collide on an uppercase MURO__OPT_D_... guard.
      case_same_p =
        write_muro!(dir, "case_same.muro", """
        data Box : Type where
          mkB : U32 → Box

        data box : Type where
          mkb : U32 → box

        def go : run Π (x : Opt Box) → Π (y : Opt box) → U32 :=
          λ (_x : Opt Box) → λ (_y : Opt box) → toU32 0
        """)

      assert :ok = Muro.check_file(case_same_p)
      assert {:ok, [h_cs, c_cs]} = Muro.emit_c(case_same_p, nif: false)
      cs_hdr = File.read!(h_cs)
      assert cs_hdr =~ "struct muro__opt_d_Box { uint8_t tag; Box *val; };"
      assert cs_hdr =~ "struct muro__opt_d_box { uint8_t tag; box *val; };"
      assert :ok = cc!(dir, ["-c", Path.basename(c_cs)], "case_same.o")

      # Hyphenated and underscored data names in Opt encode cleanly without colliding in pair tags.
      punct_p =
        write_muro!(dir, "opt_punct.muro", """
        data My-Box (A : Type) : Type where
          mkMB : A → My-Box A

        data A : Type where
          mkA : U32 → A

        data A_pair_u8 : Type where
          mkAP : U32 → A_pair_u8

        def go : run
            Π (x : Opt (My-Box (Buf U32))) →
            Π (y : Opt (My-Box U32)) →
            Π (p1 : Opt (A_pair_u8 × U32)) →
            Π (p2 : Opt (A × (U8 × U32))) → U32 :=
          λ (_x : Opt (My-Box (Buf U32))) →
            λ (_y : Opt (My-Box U32)) →
              λ (_p1 : Opt (A_pair_u8 × U32)) →
                λ (_p2 : Opt (A × (U8 × U32))) → toU32 0
        """)

      assert :ok = Muro.check_file(punct_p)
      assert {:ok, [h_pt, c_pt]} = Muro.emit_c(punct_p, nif: false, c_prefix: "p_")
      pt_hdr = File.read!(h_pt)
      assert length(Regex.scan(~r/struct muro__opt_d_MyzdBox \{/, pt_hdr)) == 1
      assert pt_hdr =~ "struct muro__opt_pair_d_Azupairzuu8_u32 {"
      assert pt_hdr =~ "struct muro__opt_pair_d_A_pair_u8_u32 {"
      assert :ok = cc!(dir, ["-c", Path.basename(c_pt)], "opt_punct.o")

      # Generic 3-tuple data carrying Opt String or Opt Slice includes muro__str / muro__slice
      # before the Opt typedefs (both in run params and in spec-aliased data fields).
      for {tag, src} <- [
            {"twobox_opt_str",
             """
             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             def go : run Π (x : TwoBox (Buf U32) (Opt String)) → U32 :=
               λ (_x : TwoBox (Buf U32) (Opt String)) → toU32 0
             """},
            {"twobox_opt_slice",
             """
             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             def go : run Π (x : TwoBox (Buf U32) (Opt Slice)) → U32 :=
               λ (_x : TwoBox (Buf U32) (Opt Slice)) → toU32 0
             """},
            {"twobox_alias_field_str",
             """
             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             def MyTB : spec Type := TwoBox (Buf U32) (Opt String)

             data Hold : Type where
               mkH : Π (x : MyTB) → Hold

             def go : run Π (h : Hold) → U32 :=
               λ (h : Hold) → match h motive (λ _ → U32) | mkH _ => toU32 0
             """}
          ] do
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [_hp, cp]} = Muro.emit_c(p, nif: false, c_prefix: "a_")
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}.o")
      end
    end

    test "value_slot_scrut rejects Opt scrutinee from polymorphic slot, Haskell linear aligns with Grade.erase, and IR nu shadowing blocks all_specs" do
      dir = tmp_dir("nits_fix4")

      # Nit 1: matching directly on monomorphic Opt loaded from a polymorphic slot unboxes and compiles cleanly,
      # while matching on polymorphic Opt A stays refused.
      for {tag, src} <- [
            {"match_slot_opt_u32",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Box (Opt U32)) → U32 :=
               λ (x : Box (Opt U32)) →
                 match x motive (λ _ → U32)
                   | box o =>
                     match o motive (λ _ → U32)
                       | wsome v => v
                       | wnone => toU32 0
             """},
            {"match_slot_opt_wrap",
             """
             data Wrap : Type where
               mkW : U32 → Wrap

             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Box (Opt Wrap)) → U32 :=
               λ (x : Box (Opt Wrap)) →
                 match x motive (λ _ → U32)
                   | box o =>
                     match o motive (λ _ → U32)
                       | wsome _w => toU32 1
                       | wnone => toU32 0
             """},
            {"match_slot_opt_box_u32",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (x : Box (Opt (Box U32))) → U32 :=
               λ (x : Box (Opt (Box U32))) →
                 match x motive (λ _ → U32)
                   | box o =>
                     match o motive (λ _ → U32)
                       | wsome _b => toU32 1
                       | wnone => toU32 0
             """}
          ],
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        p = write_muro!(dir, "#{tag}_#{mode}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [_hp, cp]} = Muro.emit_c(p, opts)
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}_#{mode}.o")
      end

      poly_slot_opt_p =
        write_muro!(dir, "match_slot_opt_poly.muro", """
        data Box (A : Type) : Type where
          box : A → Box A

        def go : run Π (-A : Type) → Π (x : Box (Opt A)) → U32 :=
          λ (-A : Type) → λ (x : Box (Opt A)) →
            match x motive (λ _ → U32)
              | box o => (λ (_y : Opt A) → toU32 0) o
        """)

      assert :ok = Muro.check_file(poly_slot_opt_p)

      assert {:error, "c:unsupported: run go: Opt in a polymorphic slot"} =
               Muro.emit_c(poly_slot_opt_p, nif: false)

      # Nit 2: Haskell linear mode keeps exact 1 as %1 -> and treats reusable grade pairs
      # consistently with Grade.erase/1.
      assert :ok = Muro.check_file("examples/grades.muro")
      {:ok, grades_book} = Muro.Load.file("examples/grades.muro")

      assert {:ok, hs_lin} =
               Muro.Emit.Haskell.render(grades_book, "examples/grades.muro", linear: true)

      assert {:ok, hs_std} =
               Muro.Emit.Haskell.render(grades_book, "examples/grades.muro", linear: false)

      assert hs_lin =~ "once :: MuroNat.Natural %1 -> MuroNat.Natural"
      assert hs_lin =~ "many :: MuroNat.Natural -> MuroNat.Natural"
      assert hs_std =~ "once :: MuroNat.Natural -> MuroNat.Natural"

      # Nit 3: raw {:nu, x, ...} binder shadows top-level spec definition of the same name in
      # Muro.IR.buf_alias_layout_in/2, while wildcard "_" does not shadow.
      shadow_nu_book = [
        %{name: "MyBuf", mode: :spec, type: :typ, body: {:bufty, {:word, {:ty, :u32}, []}}},
        %{
          name: "ShadowNu",
          mode: :spec,
          type: :typ,
          body: {:nu, "MyBuf", {:prod, {:var, "MyBuf"}, {:var, "MyBuf"}}}
        },
        %{
          name: "WildNu",
          mode: :spec,
          type: :typ,
          body: {:nu, "_", {:prod, {:var, "MyBuf"}, {:var, "_"}}}
        }
      ]

      assert Muro.IR.buf_alias_layout_in(shadow_nu_book, {:var, "ShadowNu"}) == :none

      assert Muro.IR.buf_alias_layout_in(shadow_nu_book, {:var, "WildNu"}) ==
               {:ok, {:stream, {:buf, :u32}}}
    end

    test "C header dependency ordering for Opt Stream/Atom, non-emitted polymorphic Data Opt args, and polymorphic Opt refusal" do
      dir = tmp_dir("opt_header_deps")

      # Reproducers (a) and (b): polymorphic 3-tuple Data carrying Opt (Stream ...) or Opt Atom
      # in run parameters, nested pair/Opt positions, and data fields must not emit unused Opt
      # typedefs and must compile cleanly both unprefixed and with c_prefix:.
      twobox_cases = [
        {"rep_a_twobox_opt_stream", "muro__opt_stream_u32",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def go : run Π (x : TwoBox (Buf U32) (Opt (Stream U32))) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt (Stream U32))) → toU32 0
         """},
        {"rep_a_twobox_opt_stream_export", "muro__opt_stream_u32",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def idS : run Π (s : Stream U32) → Stream U32 :=
           λ (s : Stream U32) → s

         def go : run Π (x : TwoBox (Buf U32) (Opt (Stream U32))) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt (Stream U32))) → toU32 0
         """},
        {"rep_a_twobox_pair_opt_stream", "muro__opt_stream_u32",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def go : run Π (x : TwoBox (Buf U32) (U32 × Opt (Stream U32))) → U32 :=
           λ (_x : TwoBox (Buf U32) (U32 × Opt (Stream U32))) → toU32 0
         """},
        {"rep_a_twobox_opt_opt_stream", "muro__opt_stream_u32",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def go : run Π (x : TwoBox (Buf U32) (Opt (Opt (Stream U32)))) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt (Opt (Stream U32)))) → toU32 0
         """},
        {"rep_a_field_twobox_opt_stream", "muro__opt_stream_u32",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         data Hold : Type where
           mkH : Π (x : TwoBox (Buf U32) (Opt (Stream U32))) → Hold

         def ok : run Nat := 0
         """},
        {"rep_b_twobox_opt_atom_nolit", "muro__opt_d_Atom",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def go : run Π (x : TwoBox (Buf U32) (Opt Atom)) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt Atom)) → toU32 0
         """},
        {"rep_b_twobox_opt_atom_lit", "muro__opt_d_Atom",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def a : run Atom := :ok

         def go : run Π (x : TwoBox (Buf U32) (Opt Atom)) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt Atom)) → toU32 0
         """},
        {"rep_b_twobox_pair_opt_atom", "muro__opt_d_Atom",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def a : run Atom := :ok

         def go : run Π (x : TwoBox (Buf U32) (U32 × Opt Atom)) → U32 :=
           λ (_x : TwoBox (Buf U32) (U32 × Opt Atom)) → toU32 0
         """},
        {"rep_b_twobox_opt_opt_atom", "muro__opt_d_Atom",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         def a : run Atom := :ok

         def go : run Π (x : TwoBox (Buf U32) (Opt (Opt Atom))) → U32 :=
           λ (_x : TwoBox (Buf U32) (Opt (Opt Atom))) → toU32 0
         """},
        {"rep_b_field_twobox_opt_atom", "muro__opt_d_Atom",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         data Hold : Type where
           mkH : Π (x : TwoBox (Buf U32) (Opt Atom)) → Hold

         def ok : run Nat := 0
         """},
        {"twobox_opt_poly_param_field", "muro__opt_opaque",
         """
         data TwoBox (A : Type) (B : Type) : Type where
           tbox : A → B → TwoBox A B

         data Hold (A : Type) : Type where
           mkH : Π (x : TwoBox (Buf U32) (Opt A)) → Hold A

         def ok : run Nat := 0
         """}
      ]

      for {name, absent_opt, src} <- twobox_cases,
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        tag = "#{name}_#{mode}"
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, opts)
        refute File.read!(hp) =~ absent_opt
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}.o")
      end

      # Payload validation still rejects invalid Opt payloads inside polymorphic Data arguments.
      for {name, expected, src} <- [
            {"twobox_opt_buf_param", "c:unboxed: run go: Opt of buffer",
             """
             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             def go : run Π (x : TwoBox (Buf U32) (Opt (Buf U8))) → U32 :=
               λ (_x : TwoBox (Buf U32) (Opt (Buf U8))) → toU32 0
             """},
            {"twobox_opt_unboxed_param", "c:unboxed: run go: Opt of unboxed data",
             """
             unboxed data Wrap : Type where
               mkW : U32 → Wrap

             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             def go : run Π (x : TwoBox (Buf U32) (Opt Wrap)) → U32 :=
               λ (_x : TwoBox (Buf U32) (Opt Wrap)) → toU32 0
             """},
            {"twobox_opt_buf_field", "c:unboxed: type Hold: Opt of buffer",
             """
             data TwoBox (A : Type) (B : Type) : Type where
               tbox : A → B → TwoBox A B

             data Hold : Type where
               mkH : Π (x : TwoBox (Buf U32) (Opt (Buf U8))) → Hold

             def ok : run Nat := 0
             """}
          ] do
        p = write_muro!(dir, "#{name}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false, c_prefix: "p_")
      end

      # Reproducer (c) and Nit 1: direct Opt (Stream ...), Opt Atom, nested Opts, data fields,
      # spec-aliased Stream/Buf fields, Atom without literals, and full Opt payload matrix
      # declare dependencies before Opt structs and compile cleanly both prefixed and unprefixed.
      direct_cases = [
        {"rep_c_field_opt_stream_buf",
         """
         data Hold : Type where
           mkH : Π (x : Opt (Stream (Buf U32))) → Hold

         def ok : run Nat := 0
         """},
        {"rep_c_field_alias_opt_stream_buf",
         """
         def BufS : spec Type := Stream (Buf U32)

         data Hold : Type where
           mkH : Π (x : Opt BufS) → Hold

         def ok : run Nat := 0
         """},
        {"nit1_direct_opt_stream",
         """
         def go : run Π (x : Opt (Stream U32)) → U32 :=
           λ (_x : Opt (Stream U32)) → toU32 0
         """},
        {"nit1_direct_opt_stream_with_export",
         """
         def idS : run Π (s : Stream U32) → Stream U32 :=
           λ (s : Stream U32) → s

         def go : run Π (x : Opt (Stream U32)) → U32 :=
           λ (_x : Opt (Stream U32)) → toU32 0
         """},
        {"nit1_direct_opt_opt_stream",
         """
         def go : run Π (x : Opt (Opt (Stream U32))) → U32 :=
           λ (_x : Opt (Opt (Stream U32))) → toU32 0
         """},
        {"nit1_field_opt_stream",
         """
         data Hold : Type where
           mkH : Π (x : Opt (Stream U32)) → Hold

         def ok : run Nat := 0
         """},
        {"nit1_direct_opt_atom_nolit",
         """
         def go : run Π (x : Opt Atom) → U32 :=
           λ (_x : Opt Atom) → toU32 0
         """},
        {"nit1_direct_opt_atom_lit",
         """
         def a : run Atom := :ok

         def go : run Π (x : Opt Atom) → U32 :=
           λ (_x : Opt Atom) → toU32 0
         """},
        {"nit1_direct_opt_opt_atom",
         """
         def a : run Atom := :ok

         def go : run Π (x : Opt (Opt Atom)) → U32 :=
           λ (_x : Opt (Opt Atom)) → toU32 0
         """},
        {"nit1_direct_atom_nolit",
         """
         def go : run Π (x : Atom) → U32 :=
           λ (_x : Atom) → toU32 0
         """},
        {"nit1_field_opt_atom_nolit",
         """
         data Hold : Type where
           mkH : Π (x : Opt Atom) → Hold

         def ok : run Nat := 0
         """},
        {"nit1_field_opt_atom_lit",
         """
         def a : run Atom := :ok

         data Hold : Type where
           mkH : Π (x : Opt Atom) → Hold

         def ok : run Nat := 0
         """},
        {"nit1_pair_atom_unpack_nolit",
         """
         def go : run Π (p : U32 × Atom) → U32 :=
           λ (p : U32 × Atom) → let (n, _a) = p in n
         """},
        {"nit1_internal_stream_alias",
         """
         def MyS : spec Type := Stream U32

         def helper : run internal Π (s : MyS) → U32 :=
           λ (_s : MyS) → toU32 0

         def ok : run U32 := toU32 1
         """},
        {"opt_matrix_all_payloads",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         data Color : Type where
           red : Color
           blue : Color

         def a : run Atom := :ok

         data AllOpts : Type where
           mkAll :
             Π (s : Opt String) →
             Π (sl : Opt Slice) →
             Π (st : Opt (Stream U32)) →
             Π (at : Opt Atom) →
             Π (pr : Opt (U32 × U8)) →
             Π (en : Opt Color) →
             Π (bx : Opt (Box U32)) →
             Π (bb : Opt (Box (Buf U32))) →
             Π (oo : Opt (Opt U32)) →
             AllOpts

         def noneSl : run Opt Slice := wnone
         def noneOO : run Opt (Opt U32) := wnone

         def directSome : run Π (x : U32) → U32 :=
           λ (x : U32) →
             match (wsome x) motive (λ _ → U32)
               | wsome v => v
               | wnone => toU32 0

         def go : run Π (x : AllOpts) → U32 :=
           λ (_x : AllOpts) → toU32 0
         """}
      ]

      for {name, src} <- direct_cases,
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        tag = "#{name}_#{mode}"
        p = write_muro!(dir, "#{tag}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, opts)

        if name == "nit1_direct_opt_stream_with_export" do
          assert File.read!(hp) =~ "typedef struct muro__stream muro__stream;"
          refute File.read!(cp) =~ "typedef struct muro__stream muro__stream;"
        end

        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{tag}.o")
      end

      # Nit 2: Opt with a polymorphic/opaque payload (WrapOpt and polymorphic Opt A) is refused
      # with a clear named error rather than emitting invalid `void *` conversions.
      for {name, expected, src} <- [
            {"nit2_wrapopt_u32", "c:unsupported: run go: Opt of polymorphic payload",
             """
             data WrapOpt (A : Type) : Type where
               mkWO : Opt A → WrapOpt A

             def go : run Π (w : WrapOpt U32) → U32 :=
               λ (w : WrapOpt U32) →
                 match w motive (λ _ → U32)
                   | mkWO o =>
                     match o motive (λ _ → U32)
                       | wsome v => v
                       | wnone => toU32 0
             """},
            {"nit2_wrapopt_nat", "c:unsupported: run go: Opt of polymorphic payload",
             """
             data WrapOpt (A : Type) : Type where
               mkWO : Opt A → WrapOpt A

             def go : run Π (w : WrapOpt Nat) → Nat :=
               λ (w : WrapOpt Nat) →
                 match w motive (λ _ → Nat)
                   | mkWO o =>
                     match o motive (λ _ → Nat)
                       | wsome v => v
                       | wnone => 0
             """},
            {"nit2_wrapopt_unused", "c:unsupported: type WrapOpt: Opt of polymorphic payload",
             """
             data WrapOpt (A : Type) : Type where
               mkWO : Opt A → WrapOpt A

             def ok : run Nat := 0
             """},
            {"nit2_wrapopt_nested", "c:unsupported: type WrapOpt2: Opt of polymorphic payload",
             """
             data WrapOpt2 (A : Type) : Type where
               mkWO2 : Opt (Opt A) → WrapOpt2 A

             def ok : run Nat := 0
             """},
            {"nit2_poly_opt_id", "c:unsupported: run idOpt: Opt of polymorphic payload",
             """
             def idOpt : run Π (-A : Type) → Π (o : Opt A) → Opt A :=
               λ (-A : Type) → λ (o : Opt A) → o
             """}
          ] do
        p = write_muro!(dir, "#{name}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false, c_prefix: "p_")
      end

      # Verilog --explain lists Buf runs alongside other out-of-fragment runs and still refuses
      # books where Buf only appears in a data declaration.
      v_explain_p =
        write_muro!(dir, "verilog_buf_explain.muro", """
        def touch : run U32 :=
          withBuf U32 (toU64 2) (toU32 0) U32 (λ (b : Buf U32) →
            let (v, _b1) = bufGet b (toU64 0) in
            match v motive (λ _ → U32)
              | wsome x => x
              | wnone => toU32 0)

        def badStr : run String := "hi"
        """)

      assert :ok = Muro.check_file(v_explain_p)
      assert {:error, "verilog: unsupported Buf in touch"} = Muro.emit_verilog(v_explain_p)

      assert {:error, explain_msg} = Muro.emit_verilog(v_explain_p, explain: true)

      assert explain_msg =~
               "verilog:scope: run touch: withBuf (Buf) is outside the Verilog fragment"

      assert explain_msg =~
               "verilog:scope: run badStr: result uses String, which is outside the Verilog fragment"

      v_data_p =
        write_muro!(dir, "verilog_buf_data.muro", """
        data Holder : Type where
          mkH : Buf U32 → Holder

        def ok : run U32 := toU32 0
        """)

      assert :ok = Muro.check_file(v_data_p)
      assert {:error, "verilog: unsupported Buf in Holder"} = Muro.emit_verilog(v_data_p)

      assert {:error, "verilog: unsupported Buf in Holder"} =
               Muro.emit_verilog(v_data_p, explain: true)
    end

    test "wnone-first and wnone-only matches across call/ctor/let/nested/scrutinee shapes and withBuf Opt callbacks compile and run in C" do
      dir = tmp_dir("wnone_opt_join")

      # Part 1: every reproducer shape for non-tail Opt-expected positions and every scrutinee kind
      # (WBool, Nat, Enum, Data, Opt, Atom), including wnone-first, wnone-only, multi-arg calls,
      # constructors, let bindings, nested non-tail match, and direct match over a wnone-first match.
      opt_match_src = """
      data HoldOpt : Type where
        mkHO : Opt U32 → HoldOpt

      data Switch : Type where
        off : Switch
        on : Switch

      data Maybe32 : Type where
        mnone : Maybe32
        msome : U32 → Maybe32

      def takeOpt : run Π (o : Opt U32) → U32 :=
        λ (o : Opt U32) →
          match o motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 9

      def idO : run Π (o : Opt U32) → Opt U32 :=
        λ (o : Opt U32) → o

      def takeTwoOpt : run Π (o : Opt U32) → Π (k : U32) → U32 :=
        λ (o : Opt U32) → λ (k : U32) →
          match o motive (λ _ → U32)
            | wsome v => addi v k
            | wnone => addi (toU32 100) k

      def unwrapHO : run Π (h : HoldOpt) → U32 :=
        λ (h : HoldOpt) →
          match h motive (λ _ → U32)
            | mkHO o => takeOpt o

      def callWnoneFirst : run Π (b : WBool) → Π (x : U32) → U32 :=
        λ (b : WBool) → λ (x : U32) →
          takeOpt (match b motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wsome x)

      def callWnoneBoth : run Π (b : WBool) → U32 :=
        λ (b : WBool) →
          takeOpt (match b motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wnone)

      def multiArgWnoneFirst : run Π (b : WBool) → Π (c : WBool) → Π (x : U32) → U32 :=
        λ (b : WBool) → λ (c : WBool) → λ (x : U32) →
          takeTwoOpt
            (match b motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wsome x)
            (match c motive (λ _ → U32)
              | wtrue => toU32 10
              | wfalse => toU32 20)

      def multiArgWnoneBoth : run Π (b : WBool) → U32 :=
        λ (b : WBool) →
          takeTwoOpt
            (match b motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wnone)
            (toU32 5)

      def ctorWnoneFirst : run Π (b : WBool) → Π (x : U32) → U32 :=
        λ (b : WBool) → λ (x : U32) →
          unwrapHO (mkHO (match b motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wsome x))

      def ctorWnoneBoth : run Π (b : WBool) → U32 :=
        λ (b : WBool) →
          unwrapHO (mkHO (match b motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wnone))

      def letWnoneFirst : run Π (b : WBool) → Π (x : U32) → U32 :=
        λ (b : WBool) → λ (x : U32) →
          (λ (o : Opt U32) → takeOpt o)
            (match b motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wsome x)

      def letWnoneBoth : run Π (b : WBool) → U32 :=
        λ (b : WBool) →
          (λ (o : Opt U32) → takeOpt o)
            (match b motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wnone)

      def nestedWnoneFirst : run Π (a : WBool) → Π (b : WBool) → Π (x : U32) → U32 :=
        λ (a : WBool) → λ (b : WBool) → λ (x : U32) →
          takeOpt (match a motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse =>
              match b motive (λ _ → Opt U32)
                | wtrue => wnone
                | wfalse => wsome x)

      def nestedWnoneBoth : run Π (a : WBool) → Π (b : WBool) → U32 :=
        λ (a : WBool) → λ (b : WBool) →
          takeOpt (match a motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse =>
              match b motive (λ _ → Opt U32)
                | wtrue => wnone
                | wfalse => wnone)

      def directMatchWnoneFirst : run Π (b : WBool) → Π (x : U32) → U32 :=
        λ (b : WBool) → λ (x : U32) →
          match (match b motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wsome x)
          motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 77

      def natWnoneFirst : run Π (n : Nat) → U32 :=
        λ (n : Nat) →
          takeOpt (match n motive (λ _ → Opt U32)
            | 0 => wnone
            | suc y => wsome (toU32 y))

      def swOff : run Switch := off
      def swOn : run Switch := on
      def mbNone : run Maybe32 := mnone
      def mbSome : run Π (x : U32) → Maybe32 := λ (x : U32) → msome x

      def enumWnoneFirst : run Π (sw : Switch) → Π (x : U32) → U32 :=
        λ (sw : Switch) → λ (x : U32) →
          takeOpt (idO (match sw motive (λ _ → Opt U32)
            | off => wnone
            | on => wsome x))

      def dataWnoneFirst : run Π (m : Maybe32) → U32 :=
        λ (m : Maybe32) →
          takeOpt (idO (match m motive (λ _ → Opt U32)
            | mnone => wnone
            | msome x => wsome x))

      def optWnoneFirst : run Π (o : Opt U32) → Π (x : U32) → U32 :=
        λ (o : Opt U32) → λ (x : U32) →
          takeOpt (match o motive (λ _ → Opt U32)
            | wsome _ => wnone
            | wnone => wsome x)

      def atomLitA : run Atom := :empty
      def atomLitB : run Atom := :full

      def atomWnoneFirst : run Π (a : Atom) → Π (x : U32) → U32 :=
        λ (a : Atom) → λ (x : U32) →
          takeOpt (match a motive (λ _ → Opt U32)
            | :empty => wnone
            | :full => wsome x)
      """

      # Verify Muro.IR.Check and Muro.IR.Anf infer concrete {:opt, :u32} on wnone-first matches.
      {opt_book, {:ok, opt_funs}} = check_and_elab(opt_match_src)
      assert :ok = Muro.IR.Check.check(opt_funs, book: opt_book)
      anf_funs = Muro.IR.Anf.funs(opt_funs, book: opt_book)
      assert :ok = Muro.IR.Check.check(anf_funs, book: opt_book)
      anf_call = Enum.find(anf_funs, &(&1.name == "callWnoneFirst"))
      assert {:let, _, {:opt, :u32}, _, {:match, _, _}, _} = find_let(anf_call.body)

      for {mode, emit_opts, pfx} <- [
            {"plain", [nif: false], ""},
            {"noshare", [nif: false, share: false], ""},
            {"pref", [nif: false, c_prefix: "p_"], "p_"}
          ] do
        tag = "opt_match_#{mode}"
        p = write_muro!(dir, "#{tag}.muro", opt_match_src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, emit_opts)

        main_c = """
        #include <assert.h>
        #include "#{Path.basename(hp)}"

        int main(void) {
          assert(#{pfx}callWnoneFirst(1, 31) == 9);
          assert(#{pfx}callWnoneFirst(0, 31) == 31);
          assert(#{pfx}callWnoneBoth(1) == 9);
          assert(#{pfx}callWnoneBoth(0) == 9);

          assert(#{pfx}multiArgWnoneFirst(1, 1, 7) == 110);
          assert(#{pfx}multiArgWnoneFirst(0, 1, 7) == 17);
          assert(#{pfx}multiArgWnoneFirst(0, 0, 7) == 27);
          assert(#{pfx}multiArgWnoneBoth(1) == 105);
          assert(#{pfx}multiArgWnoneBoth(0) == 105);

          assert(#{pfx}ctorWnoneFirst(1, 41) == 9);
          assert(#{pfx}ctorWnoneFirst(0, 41) == 41);
          assert(#{pfx}ctorWnoneBoth(1) == 9);
          assert(#{pfx}ctorWnoneBoth(0) == 9);

          assert(#{pfx}letWnoneFirst(1, 51) == 9);
          assert(#{pfx}letWnoneFirst(0, 51) == 51);
          assert(#{pfx}letWnoneBoth(1) == 9);
          assert(#{pfx}letWnoneBoth(0) == 9);

          assert(#{pfx}nestedWnoneFirst(1, 0, 61) == 9);
          assert(#{pfx}nestedWnoneFirst(0, 1, 61) == 9);
          assert(#{pfx}nestedWnoneFirst(0, 0, 61) == 61);
          assert(#{pfx}nestedWnoneBoth(1, 0) == 9);
          assert(#{pfx}nestedWnoneBoth(0, 0) == 9);

          assert(#{pfx}directMatchWnoneFirst(1, 88) == 77);
          assert(#{pfx}directMatchWnoneFirst(0, 88) == 88);

          assert(#{pfx}natWnoneFirst(0) == 9);
          assert(#{pfx}natWnoneFirst(4) == 3);

          assert(#{pfx}enumWnoneFirst(#{pfx}swOff(), 19) == 9);
          assert(#{pfx}enumWnoneFirst(#{pfx}swOn(), 19) == 19);

          assert(#{pfx}dataWnoneFirst(#{pfx}mbNone()) == 9);
          assert(#{pfx}dataWnoneFirst(#{pfx}mbSome(23)) == 23);

          muro__opt_u32 some_v = {1, 5};
          muro__opt_u32 none_v = {0, 0};
          assert(#{pfx}optWnoneFirst(some_v, 67) == 9);
          assert(#{pfx}optWnoneFirst(none_v, 67) == 67);

          assert(#{pfx}atomWnoneFirst(#{pfx}atomLitA(), 73) == 9);
          assert(#{pfx}atomWnoneFirst(#{pfx}atomLitB(), 73) == 73);
          return 0;
        }
        """

        main_path = Path.join(dir, "#{tag}_main.c")
        File.write!(main_path, main_c)
        bin = Path.join(dir, "#{tag}_bin")
        assert :ok = cc!(dir, [Path.basename(cp), Path.basename(main_path)], bin)
        assert {"", 0} = System.cmd(bin, [], stderr_to_stdout: true)
      end

      # Part 2: withBuf ... (Opt T) callbacks returning wnone, wnone-first match, wnone-only match,
      # and sliceFold starting at wnone, in both tail and non-tail positions.
      withbuf_opt_src = """
      def takeOpt : run Π (o : Opt U32) → U32 :=
        λ (o : Opt U32) →
          match o motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 9

      def wbMatchTail : run Π (flg : WBool) → Opt U32 :=
        λ (flg : WBool) →
          withBuf U32 (toU64 2) (toU32 42) (Opt U32) (λ (buf : Buf U32) →
            match flg motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => let (v, _b1) = bufGet buf (toU64 0) in v)

      def wbMatchCall : run Π (flg : WBool) → U32 :=
        λ (flg : WBool) →
          takeOpt (withBuf U32 (toU64 2) (toU32 42) (Opt U32) (λ (buf : Buf U32) →
            match flg motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => let (v, _b1) = bufGet buf (toU64 0) in v))

      def wbMatchScrut : run Π (flg : WBool) → U32 :=
        λ (flg : WBool) →
          match (withBuf U32 (toU64 2) (toU32 42) (Opt U32) (λ (buf : Buf U32) →
            match flg motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => let (v, _b1) = bufGet buf (toU64 0) in v))
          motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 13

      def wbNoneTail : run Opt U32 :=
        withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) → wnone)

      def wbNoneCall : run U32 :=
        takeOpt (withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) → wnone))

      def wbNoneLet : run U32 :=
        (λ (o : Opt U32) → takeOpt o)
          (withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) → wnone))

      def wbNoneBoth : run Π (flg : WBool) → Opt U32 :=
        λ (flg : WBool) →
          withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (b : Buf U32) →
            let (_n, _b1) = bufLen b in
            match flg motive (λ _ → Opt U32)
              | wtrue => wnone
              | wfalse => wnone)

      def wbFoldNone : run Π (s : Slice) → Opt U32 :=
        λ (s : Slice) →
          withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) →
            sliceFold (Opt U32) wnone
              (λ (c : U8) → λ (_ : Slice) → λ (_acc : Opt U32) → wsome (asU32 c))
              s)

      def matchArmWbNone : run Π (flg : WBool) → Opt U32 :=
        λ (flg : WBool) →
          match flg motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) → wnone)
      """

      for {mode, emit_opts, pfx} <- [
            {"plain", [nif: false], ""},
            {"pref", [nif: false, c_prefix: "p_"], "p_"}
          ] do
        tag = "withbuf_opt_#{mode}"
        p = write_muro!(dir, "#{tag}.muro", withbuf_opt_src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [hp, cp]} = Muro.emit_c(p, emit_opts)

        main_c = """
        #include <assert.h>
        #include "#{Path.basename(hp)}"

        int main(void) {
          muro__opt_u32 r1 = #{pfx}wbMatchTail(1);
          assert(r1.tag == 0);
          muro__opt_u32 r2 = #{pfx}wbMatchTail(0);
          assert(r2.tag == 1 && r2.val == 42);

          assert(#{pfx}wbMatchCall(1) == 9);
          assert(#{pfx}wbMatchCall(0) == 42);
          assert(#{pfx}wbMatchScrut(1) == 13);
          assert(#{pfx}wbMatchScrut(0) == 42);

          muro__opt_u32 r3 = #{pfx}wbNoneTail();
          assert(r3.tag == 0);
          assert(#{pfx}wbNoneCall() == 9);
          assert(#{pfx}wbNoneLet() == 9);
          assert(#{pfx}wbNoneBoth(1).tag == 0);
          assert(#{pfx}wbNoneBoth(0).tag == 0);

          static const uint8_t bytes[2] = {7, 11};
          muro__slice s_empty = muro__slice_empty();
          muro__slice s_nonempty = {bytes, 2};
          assert(#{pfx}wbFoldNone(s_empty).tag == 0);
          muro__opt_u32 rf = #{pfx}wbFoldNone(s_nonempty);
          assert(rf.tag == 1 && rf.val == 11);
          assert(#{pfx}matchArmWbNone(1).tag == 0);
          assert(#{pfx}matchArmWbNone(0).tag == 0);
          return 0;
        }
        """

        main_path = Path.join(dir, "#{tag}_main.c")
        File.write!(main_path, main_c)
        bin = Path.join(dir, "#{tag}_bin")
        assert :ok = cc!(dir, [Path.basename(cp), Path.basename(main_path)], bin)
        assert {"", 0} = System.cmd(bin, [], stderr_to_stdout: true)
      end

      # Part 3: monomorphic Opt aliases, slot boxing, and pair boxing compile cleanly, while
      # genuinely mismatched Opt types, polymorphic pair/stream Opt wrappers (Nit 2),
      # polymorphic Opt slots, and non-Data / escaping withBuf arms remain refused.
      for {name, src} <- [
            {"norm_opt_alias_match",
             """
             def MyElem : spec Type := U32

             def go : run Π (b : WBool) → Π (x : U32) → Opt MyElem :=
               λ (b : WBool) → λ (x : U32) →
                 match b motive (λ _ → Opt MyElem)
                   | wtrue => wnone
                   | wfalse => wsome x
             """},
            {"norm_opt_alias_var_arg",
             """
             def MyElem : spec Type := U32

             def takeOpt : run Π (o : Opt U32) → U32 :=
               λ (o : Opt U32) →
                 match o motive (λ _ → U32)
                   | wsome v => v
                   | wnone => toU32 0

             def go : run Π (o : Opt MyElem) → U32 :=
               λ (o : Opt MyElem) → takeOpt o
             """},
            {"slot_box_wnone_match",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (b : WBool) → Π (x : U32) → Box (Opt U32) :=
               λ (b : WBool) → λ (x : U32) →
                 box (match b motive (λ _ → Opt U32)
                   | wtrue => wnone
                   | wfalse => wsome x)
             """},
            {"slot_box_wnone_only_match",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (b : WBool) → Box (Opt U32) :=
               λ (b : WBool) →
                 box (match b motive (λ _ → Opt U32)
                   | wtrue => wnone
                   | wfalse => wnone)
             """},
            {"pair_wnone_match",
             """
             def go : run Π (b : WBool) → Π (x : U32) → Opt U32 × U32 :=
               λ (b : WBool) → λ (x : U32) →
                 (match b motive (λ _ → Opt U32)
                   | wtrue => wnone
                   | wfalse => wsome x, toU32 1)
             """}
          ],
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        p = write_muro!(dir, "#{name}_#{mode}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [_hp, cp]} = Muro.emit_c(p, opts)
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{name}_#{mode}.o")
      end

      for {name, expected, src} <- [
            {"nit2_wrappo_unused", "c:unsupported: type WrapPO: Opt of polymorphic payload",
             """
             data WrapPO (A : Type) : Type where
               mkWPO : Opt (A × U32) → WrapPO A

             def ok : run Nat := 0
             """},
            {"nit2_wrapso_unused", "c:unsupported: type WrapSO: Opt of polymorphic payload",
             """
             data WrapSO (A : Type) : Type where
               mkWSO : Opt (Stream A) → WrapSO A

             def ok : run Nat := 0
             """},
            {"nit2_wrappo_match", "c:unsupported: run go: Opt of polymorphic payload",
             """
             data WrapPO (A : Type) : Type where
               mkWPO : Opt (A × U32) → WrapPO A

             def go : run Π (w : WrapPO U32) → U32 :=
               λ (w : WrapPO U32) →
                 match w motive (λ _ → U32)
                   | mkWPO o =>
                     match o motive (λ _ → U32)
                       | wsome _ => toU32 1
                       | wnone => toU32 0
             """},
            {"nit2_wrapso_unpack", "c:unsupported: type WrapSO: Opt of polymorphic payload",
             """
             data WrapSO (A : Type) : Type where
               mkWSO : Opt (Stream A) → WrapSO A

             def go : run Π (w : WrapSO U32) → U32 :=
               λ (w : WrapSO U32) →
                 match w motive (λ _ → U32)
                   | mkWSO _o => toU32 0
             """},
            {"nit2_poly_opt_pair_id", "c:unsupported: run idPO: Opt of polymorphic payload",
             """
             def idPO : run Π (-A : Type) → Π (o : Opt (A × U32)) → Opt (A × U32) :=
               λ (-A : Type) → λ (o : Opt (A × U32)) → o
             """},
            {"nit2_poly_opt_stream_id", "c:unsupported: run idSO: Opt of polymorphic payload",
             """
             def idSO : run Π (-A : Type) → Π (o : Opt (Stream A)) → Opt (Stream A) :=
               λ (-A : Type) → λ (o : Opt (Stream A)) → o
             """},
            {"nit2_wrappo_cross_concrete", "c:unsupported: run go: mismatched Opt layout",
             """
             data WrapPO (A : Type) : Type where
               mkWPO : Opt (A × U32) → WrapPO A

             def go : run Π (w : WrapPO U32) → Opt (U32 × U32) :=
               λ (w : WrapPO U32) →
                 match w motive (λ _ → Opt (U32 × U32))
                   | mkWPO o => o
             """},
            {"nit2_wrapso_cross_concrete", "c:unsupported: run go: mismatched Opt layout",
             """
             data WrapSO (A : Type) : Type where
               mkWSO : Opt (Stream A) → WrapSO A

             def go : run Π (w : WrapSO U32) → Opt (Stream U32) :=
               λ (w : WrapSO U32) →
                 match w motive (λ _ → Opt (Stream U32))
                   | mkWSO o => o
             """}
          ] do
        p = write_muro!(dir, "#{name}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false, c_prefix: "p_")
      end

      # Muro.IR.Check negative tests: withBuf still refuses polymorphic {:opt, :opaque} variables
      # and buffer escapes even when hidden in a second arm after wnone.
      poly_opt_var = [
        %{
          name: "bad_poly_opt_var",
          export: true,
          params: [{"o", {:opt, :opaque}, :affine}],
          ret: {:opt, :opaque},
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine, {:var, "o"}}
        }
      ]

      assert {:error, errs} = IRCheck.check(poly_opt_var)

      assert Enum.any?(
               errs,
               &String.contains?(&1, "withBuf result layout {:opt, :opaque} is not Data")
             )

      poly_opt_arm2 = [
        %{
          name: "bad_poly_opt_arm2",
          export: true,
          params: [{"flg", :wbool, :reuse}, {"o", {:opt, :opaque}, :affine}],
          ret: {:opt, :opaque},
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine,
             {:match, {:var, "flg"},
              [
                {:arm, "wtrue", [], {:wrd, :u8, :none, []}},
                {:arm, "wfalse", [], {:var, "o"}}
              ]}}
        }
      ]

      assert {:error, errs} = IRCheck.check(poly_opt_arm2)

      assert Enum.any?(
               errs,
               &String.contains?(&1, "withBuf result layout {:opt, :opaque} is not Data")
             )

      buf_escape_arm2 = [
        %{
          name: "bad_buf_arm2",
          export: true,
          params: [{"flg", :wbool, :reuse}],
          ret: {:opt, :u32},
          body:
            {:with_buf, :u32, {:wrd, :u64, {:lit, :u64, 2}, []},
             {:wrd, :u32, {:lit, :u32, 0}, []}, "b", :affine,
             {:match, {:var, "flg"},
              [
                {:arm, "wtrue", [], {:wrd, :u8, :none, []}},
                {:arm, "wfalse", [], {:var, "b"}}
              ]}}
        }
      ]

      assert {:error, errs} = IRCheck.check(buf_escape_arm2)
      assert Enum.any?(errs, &String.contains?(&1, "withBuf result contains a buffer"))
    end

    test "step0 collision, monomorphic Opt aliases, C loop fit_ok, fold layout join, and direct wnone-only match scrutinees" do
      dir = tmp_dir("fix7_regressions")

      # Bug 1 + Bug 2 + Bug 4 + Nit 2 positive C compile-and-run regressions (plain and prefixed).
      pos_src = """
      def Word32 : spec Type := U32
      def AliasW : spec Type := Word32
      def IdTy : spec Π (A : Type) → Type := λ (A : Type) → A
      def ConstU32 : spec Π (_ : Nat) → Type := λ (_ : Nat) → U32
      def State : spec Type := U32
      def A32 : spec Type := U32
      def B32 : spec Type := U32
      def MyElem : spec Type := U32
      def MyU32 : spec Type := U32
      def AliasU32 : spec Type := MyU32

      data Box (A : Type) : Type where
        box : A → Box A

      data Tok : Type where
        tok : Nat → Tok

      data Out : Type where
        out : U64 → Out

      data WrapOptW : Type where
        wrapOptW : Opt Word32 → WrapOptW

      data WrapOptAlias : Type where
        wrapOptAlias : Opt AliasW → WrapOptAlias

      data WrapOptIdW : Type where
        wrapOptIdW : Opt (IdTy Word32) → WrapOptIdW

      data WrapOptConst : Type where
        wrapOptConst : Opt (ConstU32 0) → WrapOptConst

      def PairW : spec Type := U32 × U32
      data WrapOptPairW : Type where
        wrapOptPairW : Opt PairW → WrapOptPairW

      data ChainOpt : Type where
        chainOpt : Π (-MyU32 : Nat) → Opt AliasU32 → ChainOpt

      def mkWrapOptW : run Π (x : Opt Word32) → WrapOptW := λ (x : Opt Word32) → wrapOptW x
      def unWrapOptW : run Π (w : WrapOptW) → Opt Word32 :=
        λ (w : WrapOptW) → match w motive (λ _ → Opt Word32) | wrapOptW x => x

      def mkWrapOptAlias : run Π (x : Opt AliasW) → WrapOptAlias := λ (x : Opt AliasW) → wrapOptAlias x
      def mkWrapOptIdW : run Π (x : Opt (IdTy Word32)) → WrapOptIdW := λ (x : Opt (IdTy Word32)) → wrapOptIdW x
      def mkWrapOptConst : run Π (x : Opt (ConstU32 0)) → WrapOptConst := λ (x : Opt (ConstU32 0)) → wrapOptConst x
      def mkWrapOptPairW : run Π (x : Opt PairW) → WrapOptPairW := λ (x : Opt PairW) → wrapOptPairW x
      def mkChainOpt : run Π (x : Opt AliasU32) → ChainOpt := λ (x : Opt AliasU32) → chainOpt 0 x

      -- Non-Opt Box (Opt A) in a book that also has monomorphic Opt Word32 must remain accepted.
      def ignoreBoxOpt : run Π (-A : Type) → Π (_b : Box (Opt A)) → Nat :=
        λ (-A : Type) → λ (_b : Box (Opt A)) → 0

      def unpack : run Π (-A : Type) → Π (b : Box A) → A :=
        λ (-A : Type) → λ (b : Box A) →
          match b motive (λ _ → A)
            | box x => x

      -- Bug 1: source run named step0 alongside sliceFold generating step0.
      def countBytes : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (_c : U8) → λ (_r : Slice) → λ (acc : U64) → addi acc (toU64 1))
            s

      def step0 : run Π (+ s : Slice) → Out :=
        λ (+ s : Slice) → out (countBytes s)

      def readOut : run Π (o : Out) → U64 :=
        λ (o : Out) → match o motive (λ _ → U64) | out n => n

      -- Bug 3 positive: unpack String in fold start and body, unpack Tok in match scrutinee,
      -- unpack Pair in letp, unpack U64/I64 in buffer ops.
      def foldUnpackStr : run Π (b : Box String) → Π (+ s : Slice) → Nat :=
        λ (b : Box String) → λ (+ s : Slice) →
          strLen (sliceFold String (unpack String b) (λ (_c : U8) → λ (_r : Slice) → λ (acc : String) → acc) s)

      def foldUnpackStrBody : run Π (+ b : Box String) → Π (+ s : Slice) → Nat :=
        λ (+ b : Box String) → λ (+ s : Slice) →
          strLen (sliceFold String "" (λ (_c : U8) → λ (_r : Slice) → λ (_acc : String) → unpack String b) s)

      def matchUnpackTok : run Π (b : Box Tok) → Nat :=
        λ (b : Box Tok) →
          (λ (t : Tok) →
            match t motive (λ _ → Nat)
              | tok n => n) (unpack Tok b)

      def matchUnpackWBool : run Π (b : Box WBool) → Nat :=
        λ (b : Box WBool) →
          match (unpack WBool b) motive (λ _ → Nat)
            | wtrue => 1
            | wfalse => 0

      def matchUnpackNat : run Π (b : Box Nat) → Nat :=
        λ (b : Box Nat) →
          match (unpack Nat b) motive (λ _ → Nat)
            | 0 => 0
            | suc k => k

      def letpUnpackPair : run Π (b : Box (U32 × U32)) → U32 :=
        λ (b : Box (U32 × U32)) →
          let (x, y) = unpack (U32 × U32) b in
          (λ (a : U32) → λ (c : U32) → addi a c) x y

      def bufUnpackArgs : run Π (blen : Box U64) → Π (bval : Box I64) → I64 :=
        λ (blen : Box U64) → λ (bval : Box I64) →
          withBuf I64 (unpack U64 blen) (unpack I64 bval) I64
            (λ (buf : Buf I64) →
              let (o, _b1) = bufGet buf (toU64 0) in
              match o motive (λ _ → I64)
                | wsome v => v
                | wnone => toI64 0)

      -- Bug 4: recursive layout join on sliceFold/bytesFold with spec aliases and inline type match.
      def foldPairSpec : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          let (x, y) =
            sliceFold (U32 × State) (toU32 1, toU32 2)
              (λ (c : U8) → λ (_r : Slice) → λ (acc : U32 × State) →
                let (a, b) = acc in
                (addi a (asU32 c), addi b (toU32 1)))
              s
          in
          addi x y

      def foldPairBothSpec : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          let (x, y) =
            sliceFold (A32 × B32) (toU32 10, toU32 20)
              (λ (_c : U8) → λ (_r : Slice) → λ (acc : A32 × B32) →
                let (a, b) = acc in
                (addi a (toU32 1), addi b (toU32 2)))
              s
          in
          addi x y

      def foldOptSpecSome : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          match
            (sliceFold (Opt MyElem) (wsome (toU32 5))
              (λ (_c : U8) → λ (_r : Slice) → λ (acc : Opt MyElem) → acc)
              s) motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 0

      def foldInlineMatchTy : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          sliceFold (match wtrue motive (λ _ → Type) | wtrue => U32 | wfalse => U64)
            (toU32 3)
            (λ (_c : U8) → λ (_r : Slice) → λ (acc : U32) → addi acc (toU32 1))
            s

      -- Nit 2: direct match scrutinee over wnone-only withBuf and wnone-only match.
      def matchDirectWbNone : run U32 :=
        match (withBuf U32 (toU64 2) (toU32 0) (Opt U32) (λ (_b : Buf U32) → wnone))
          motive (λ _ → U32)
          | wsome v => v
          | wnone => toU32 77

      def matchDirectWbLetpNone : run U32 :=
        match (withBuf U32 (toU64 3) (toU32 9) (Opt U32)
          (λ (b : Buf U32) → let (_n, _b1) = bufLen b in wnone))
          motive (λ _ → U32)
          | wsome v => v
          | wnone => toU32 88

      def matchDirectWbNestedOptNone : run U32 :=
        match (withBuf U32 (toU64 2) (toU32 0) (Opt (Opt U32)) (λ (_b : Buf U32) → wnone))
          motive (λ _ → U32)
          | wsome inner =>
            (match inner motive (λ _ → U32)
              | wsome v => v
              | wnone => toU32 1)
          | wnone => toU32 99

      def matchDirectMatchNone : run Π (flg : WBool) → U32 :=
        λ (flg : WBool) →
          match (match flg motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wnone) motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 66

      def mkBoxStr : run Π (s : String) → Box String := λ (s : String) → box s
      def mkBoxTok : run Π (n : Nat) → Box Tok := λ (n : Nat) → box (tok n)
      def mkBoxWBool : run Π (b : WBool) → Box WBool := λ (b : WBool) → box b
      def mkBoxNat : run Π (n : Nat) → Box Nat := λ (n : Nat) → box n
      def mkBoxPair : run Π (a : U32) → Π (b : U32) → Box (U32 × U32) :=
        λ (a : U32) → λ (b : U32) → box (a, b)
      def mkBoxU64 : run Π (n : U64) → Box U64 := λ (n : U64) → box n
      def mkBoxI64 : run Π (n : I64) → Box I64 := λ (n : I64) → box n
      """

      pos_path = write_muro!(dir, "fix7_pos.muro", pos_src)
      assert :ok = Muro.check_file(pos_path)

      for {tag, opts, pref} <- [
            {"plain", [nif: false], ""},
            {"pref", [nif: false, c_prefix: "p_"], "p_"}
          ] do
        sub = Path.join(dir, tag)
        File.mkdir_p!(sub)
        sp = Path.join(sub, "fix7_pos.muro")
        File.write!(sp, pos_src)
        assert {:ok, [hp, cp]} = Muro.emit_c(sp, opts)

        main_path = Path.join(sub, "main.c")

        File.write!(
          main_path,
          """
          #include <assert.h>
          #include <stdint.h>
          #include "#{Path.basename(hp)}"

          int main(void) {
            const uint8_t raw[3] = {1, 2, 3};
            muro__slice s = muro__slice_of(raw, 3);
            assert(#{pref}readOut(#{pref}step0(s)) == 3);

            const uint8_t txt[4] = {'m', 'u', 'r', 'o'};
            muro__str st = {txt, 4};
            assert(#{pref}foldUnpackStr(#{pref}mkBoxStr(st), s) == 4);
            assert(#{pref}foldUnpackStrBody(#{pref}mkBoxStr(st), s) == 4);
            assert(#{pref}matchUnpackTok(#{pref}mkBoxTok(42)) == 42);
            assert(#{pref}matchUnpackWBool(#{pref}mkBoxWBool(1)) == 1);
            assert(#{pref}matchUnpackWBool(#{pref}mkBoxWBool(0)) == 0);
            assert(#{pref}matchUnpackNat(#{pref}mkBoxNat(10)) == 9);
            assert(#{pref}letpUnpackPair(#{pref}mkBoxPair(11, 31)) == 42);
            assert(#{pref}bufUnpackArgs(#{pref}mkBoxU64(2), #{pref}mkBoxI64(-7)) == -7);

            assert(#{pref}foldPairSpec(s) == 12);
            assert(#{pref}foldPairBothSpec(s) == 39);
            assert(#{pref}foldOptSpecSome(s) == 5);
            assert(#{pref}foldInlineMatchTy(s) == 6);

            assert(#{pref}matchDirectWbNone() == 77);
            assert(#{pref}matchDirectWbLetpNone() == 88);
            assert(#{pref}matchDirectWbNestedOptNone() == 99);
            assert(#{pref}matchDirectMatchNone(1) == 66);
            assert(#{pref}matchDirectMatchNone(0) == 66);
            return 0;
          }
          """
        )

        bin = Path.join(sub, "bin")
        assert :ok = cc!(sub, [Path.basename(cp), "main.c"], bin)
        assert {"", 0} = System.cmd(bin, [], stderr_to_stdout: true)
      end

      # Bug 4 + Nit 2 cross-backend check (non-Buf book across C, Rust, Zig, JS, and Go).
      xback_src = """
      def State : spec Type := U32
      def A32 : spec Type := U32
      def B32 : spec Type := U32
      def MyElem : spec Type := U32

      def a6 : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          let (x, y) =
            sliceFold (U32 × State) (toU32 1, toU32 2)
              (λ (c : U8) → λ (_r : Slice) → λ (acc : U32 × State) →
                let (a, b) = acc in
                (addi a (asU32 c), addi b (toU32 1)))
              s
          in
          addi x y

      def e2 : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          let (x, y) =
            sliceFold (A32 × B32) (toU32 1, toU32 2)
              (λ (_c : U8) → λ (_r : Slice) → λ (acc : A32 × B32) →
                let (a, b) = acc in
                (addi a (toU32 1), addi b (toU32 1)))
              s
          in
          addi x y

      def a8 : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          match
            (sliceFold (Opt MyElem) (wsome (toU32 1))
              (λ (_c : U8) → λ (_r : Slice) → λ (acc : Opt MyElem) → acc)
              s) motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 0

      def e1 : run Π (+ s : Slice) → U32 :=
        λ (+ s : Slice) →
          sliceFold (match wtrue motive (λ _ → Type) | wtrue => U32 | wfalse => U64)
            (toU32 0)
            (λ (_c : U8) → λ (_r : Slice) → λ (acc : U32) → addi acc (toU32 1))
            s

      def nit2_match_none : run Π (flg : WBool) → U32 :=
        λ (flg : WBool) →
          match (match flg motive (λ _ → Opt U32)
            | wtrue => wnone
            | wfalse => wnone) motive (λ _ → U32)
            | wsome v => v
            | wnone => toU32 77
      """

      xback_path = write_muro!(dir, "fix7_xback.muro", xback_src)
      assert :ok = Muro.check_file(xback_path)
      assert {:ok, [_xh, _xc]} = Muro.emit_c(xback_path, nif: false)
      assert {:ok, [_xrs]} = Muro.emit_rust(xback_path)
      assert {:ok, [_xzig]} = Muro.emit_zig(xback_path)
      assert {:ok, _xjs} = Muro.emit_js(xback_path)
      assert {:ok, [_xgo]} = Muro.emit_go(xback_path)

      # Bug 2 + Bug 3 negative refusal regressions (plain and prefixed C).
      # Never emit uncompilable C; every invalid slot/Opt/alias crossing is refused cleanly.
      neg_cases = [
        {"l1_box_pairu_z", "c:unboxed: run go: unboxed value in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         unboxed data PairU : Type where
           mkP : U32 → U32 → PairU

         def go : run Π (b : Box PairU) → Π (+ s : Slice) → PairU :=
           λ (b : Box PairU) → λ (+ s : Slice) →
             match b motive (λ _ → PairU)
               | box p => sliceFold PairU p (λ (_c : U8) → λ (_r : Slice) → λ (acc : PairU) → acc) s
         """},
        {"l8_box_pairu_z_bytesfold", "c:unboxed: run go: unboxed value in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         unboxed data PairU : Type where
           mkP : U32 → U32 → PairU

         def go : run Π (b : Box PairU) → Π (+ s : Bytes) → PairU :=
           λ (b : Box PairU) → λ (+ s : Bytes) →
             match b motive (λ _ → PairU)
               | box p => bytesFold PairU p (λ (_c : U8) → λ (_r : Slice) → λ (acc : PairU) → acc) s
         """},
        {"u4_loop_z_unpack_buf", "c:unboxed: run go: buffer in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         def unpack : run Π (-A : Type) → Π (b : Box A) → A :=
           λ (-A : Type) → λ (b : Box A) → match b motive (λ _ → A) | box x => x

         def go : run Π (bb : Box (Buf U32)) → Π (+ s : Slice) → Buf U32 :=
           λ (bb : Box (Buf U32)) → λ (+ s : Slice) →
             sliceFold (Buf U32) (unpack (Buf U32) bb)
               (λ (_c : U8) → λ (_r : Slice) → λ (acc : Buf U32) → acc) s
         """},
        {"u1_loop_body_unpack_pairu", "c:unboxed: run go: unboxed value in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         unboxed data PairU : Type where
           mkP : U32 → U32 → PairU

         def unpack : run Π (-A : Type) → Π (b : Box A) → A :=
           λ (-A : Type) → λ (b : Box A) → match b motive (λ _ → A) | box x => x

         def go : run Π (+ b : Box PairU) → Π (+ s : Slice) → PairU :=
           λ (+ b : Box PairU) → λ (+ s : Slice) →
             sliceFold PairU (mkP (toU32 1) (toU32 2))
               (λ (_c : U8) → λ (_r : Slice) → λ (_acc : PairU) → unpack PairU b) s
         """},
        {"u2_loop_let_unpack_pairu", "c:unboxed: run go: unboxed value in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         unboxed data PairU : Type where
           mkP : U32 → U32 → PairU

         def unpack : run Π (-A : Type) → Π (b : Box A) → A :=
           λ (-A : Type) → λ (b : Box A) → match b motive (λ _ → A) | box x => x

         def go : run Π (+ b : Box PairU) → Π (+ s : Slice) → PairU :=
           λ (+ b : Box PairU) → λ (+ s : Slice) →
             sliceFold PairU (mkP (toU32 1) (toU32 2))
               (λ (_c : U8) → λ (_r : Slice) → λ (_acc : PairU) →
                 (λ (q : PairU) → q) (unpack PairU b)) s
         """},
        {"bug2_poly_alias_data", "c:unsupported: type WrapIdA: Opt of polymorphic payload",
         """
         def IdTy : spec Π (A : Type) → Type := λ (A : Type) → A

         data WrapIdA (A : Type) : Type where
           mk : Opt (IdTy A) → WrapIdA A

         def ok : run Nat := 0
         """},
        {"bug2_shadow_alias_data", "c:unsupported: type ShadowOpt: Opt of polymorphic payload",
         """
         def Word32 : spec Type := U32

         data ShadowOpt (Word32 : Type) : Type where
           mk : Opt Word32 → ShadowOpt Word32

         def ok : run Nat := 0
         """},
        {"bug2_shadow_alias_run", "c:unsupported: run shadowRun: Opt of polymorphic payload",
         """
         def Word32 : spec Type := U32

         def shadowRun : run Π (-Word32 : Type) → Π (o : Opt Word32) → Opt Word32 :=
           λ (-Word32 : Type) → λ (o : Opt Word32) → o
         """},
        {"bug2_poly_alias_run", "c:unsupported: run idOptId: Opt of polymorphic payload",
         """
         def IdTy : spec Π (A : Type) → Type := λ (A : Type) → A

         def idOptId : run Π (-A : Type) → Π (o : Opt (IdTy A)) → Opt (IdTy A) :=
           λ (-A : Type) → λ (o : Opt (IdTy A)) → o
         """},
        {"bug2_body_slot_poly_opt", "c:unsupported: run bodyPoly: Opt in a polymorphic slot",
         """
         data Box (A : Type) : Type where
           box : A → Box A

         def bodyPoly : run Π (-A : Type) → Π (b : Box (Opt A)) → U32 :=
           λ (-A : Type) → λ (b : Box (Opt A)) →
             match b motive (λ _ → U32)
               | box o => (λ (_x : Opt A) → toU32 0) o
         """}
      ]

      for {name, expected, src} <- neg_cases do
        p = write_muro!(dir, "#{name}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false)
        assert {:error, ^expected} = Muro.emit_c(p, nif: false, c_prefix: "p_")
      end

      for {name, src} <- [
            {"l4_box_opt_z",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def go : run Π (b : Box (Opt U32)) → Π (+ s : Slice) → Opt U32 :=
               λ (b : Box (Opt U32)) → λ (+ s : Slice) →
                 match b motive (λ _ → Opt U32)
                   | box o => sliceFold (Opt U32) o (λ (_c : U8) → λ (_r : Slice) → λ (acc : Opt U32) → acc) s
             """},
            {"u3_loop_body_unpack_opt",
             """
             data Box (A : Type) : Type where
               box : A → Box A

             def unpack : run Π (-A : Type) → Π (b : Box A) → A :=
               λ (-A : Type) → λ (b : Box A) → match b motive (λ _ → A) | box x => x

             def go : run Π (+ b : Box (Opt U32)) → Π (+ s : Slice) → Opt U32 :=
               λ (+ b : Box (Opt U32)) → λ (+ s : Slice) →
                 sliceFold (Opt U32) wnone
                   (λ (_c : U8) → λ (_r : Slice) → λ (_acc : Opt U32) → unpack (Opt U32) b) s
             """},
            {"bug2_match_opt_word32",
             """
             def Word32 : spec Type := U32

             def okMatch : run Π (o : Opt Word32) → U32 :=
               λ (o : Opt Word32) →
                 match o motive (λ _ → U32)
                   | wsome v => v
                   | wnone => toU32 0
             """},
            {"bug2_direct_wb_opt_word32",
             """
             def Word32 : spec Type := U32

             def okWb : run U32 :=
               match (withBuf U32 (toU64 2) (toU32 0) (Opt Word32) (λ (_b : Buf U32) → wnone))
                 motive (λ _ → U32)
                 | wsome v => v
                 | wnone => toU32 77
             """}
          ],
          {mode, opts} <- [{"plain", [nif: false]}, {"pref", [nif: false, c_prefix: "p_"]}] do
        p = write_muro!(dir, "#{name}_#{mode}.muro", src)
        assert :ok = Muro.check_file(p)
        assert {:ok, [_hp, cp]} = Muro.emit_c(p, opts)
        assert :ok = cc!(dir, ["-c", Path.basename(cp)], "#{name}_#{mode}.o")
      end
    end

    test "cross-file quotient visibility handles Buf AST forms and hides internal names" do
      dir = tmp_dir("buf_quot_vis")

      _base =
        write_muro!(dir, "base.muro", """
        quotient Two : Type where
          aTwo : Two
          bTwo : Two
          abEq : {aTwo ≡ bTwo : Two}
        """)

      ok_path =
        write_muro!(dir, "ok_user.muro", """
        import "base.muro"

        def useBuf : run U32 :=
          withBuf U32 (toU64 2) (toU32 5) U32 (λ (b : Buf U32) →
            let (n, b1) = bufLen b in
            let (old, b2) = bufSwap (bufSet b1 (toU64 0) (toU32 9)) (toU64 0) (toU32 11) in
            let (cur, _b3) = bufGet b2 (toU64 0) in
            match old motive (λ _ → U32)
              | wsome o =>
                  (match cur motive (λ _ → U32)
                    | wsome c => addi (addi o c) (asU32 n)
                    | wnone => toU32 0)
              | wnone => toU32 0)

        def useBuf-ok : evidence {useBuf ≡ toU32 22 : U32} := refl
        """)

      assert :ok = Muro.check_file(ok_path)
      assert {:ok, [_h, _c]} = Muro.emit_c(ok_path, nif: false)

      bad_path =
        write_muro!(dir, "bad_user.muro", """
        import "base.muro"

        def leakInBuf : spec Type := Buf Two-raw
        """)

      assert {:error, msg} = Muro.check_file(bad_path)
      assert msg =~ "Two-raw is internal to the file that declares its quotient"
    end

    test "BufRefuse prunes unreachable Form B quotient_raw carriers and still refuses live ones" do
      dir = tmp_dir("buf_quot_refuse")

      same_unused =
        write_muro!(dir, "same_unused.muro", """
        def MyB : spec Type := Buf U32

        quotient QBuf : Type where
          mkQ : Buf U32 → QBuf
          qRefl : Π (b : Buf U32) → {mkQ b ≡ mkQ b : QBuf}

        quotient QBufAlias : Type where
          mkQA : MyB → QBufAlias
          qaRefl : Π (b : MyB) → {mkQA b ≡ mkQA b : QBufAlias}

        quotient QEB : Type where
          mkQEB : Π (-b : Buf U32) → Nat → QEB
          qebRefl : Π (-b : Buf U32) → Π (n : Nat) → {mkQEB b n ≡ mkQEB b n : QEB}

        def ok : run Nat := 7
        def ok-eq : evidence {ok ≡ 7 : Nat} := refl
        """)

      same_unused_u32 =
        write_muro!(dir, "same_unused_u32.muro", """
        quotient QBufV : Type where
          mkQV : Buf U32 → QBufV
          qvRefl : Π (b : Buf U32) → {mkQV b ≡ mkQV b : QBufV}

        def okU32 : run U32 := toU32 7
        """)

      _qbuf_base =
        write_muro!(dir, "qbuf_base.muro", """
        def MyBaseB : spec Type := Buf U32

        quotient QBufBase : Type where
          mkQB : Buf U32 → QBufBase
          qbRefl : Π (b : Buf U32) → {mkQB b ≡ mkQB b : QBufBase}

        quotient QBufBaseAlias : Type where
          mkQBA : MyBaseB → QBufBaseAlias
          qbaRefl : Π (b : MyBaseB) → {mkQBA b ≡ mkQBA b : QBufBaseAlias}

        quotient QBufBaseErased : Type where
          mkQBE : Π (-b : Buf U32) → Nat → QBufBaseErased
          qbeRefl : Π (-b : Buf U32) → Π (n : Nat) → {mkQBE b n ≡ mkQBE b n : QBufBaseErased}
        """)

      cross_unused =
        write_muro!(dir, "app_only.muro", """
        import "qbuf_base.muro"

        def appOk : run Nat := 42
        def appOk-eq : evidence {appOk ≡ 42 : Nat} := refl
        """)

      cross_unused_u32 =
        write_muro!(dir, "app_only_u32.muro", """
        import "qbuf_base.muro"

        def appOkU32 : run U32 := toU32 42
        """)

      # Same-file and cross-file unused Form B quotients mentioning Buf must not refuse
      # unrelated run code or leak internal *-raw carrier names.
      for {path, fn_name, expected_val, mod, forbidden_sub} <- [
            {same_unused, "ok", "7", SameUnusedMod, "QBuf"},
            {cross_unused, "appOk", "42", CrossUnusedMod, "QBufBase"}
          ] do
        assert :ok = Muro.check_file(path)

        {:ok, ex_src} = Muro.emit_file(path, mod)
        refute ex_src =~ forbidden_sub

        assert {:ok, ^expected_val} = Muro.Run.eval(path, fn_name, [])

        for emit_res <- [
              Muro.emit_c(path, nif: false),
              Muro.emit_rust(path),
              Muro.emit_rattle(path),
              Muro.emit_zig(path),
              Muro.emit_js(path),
              Muro.emit_go(path),
              Muro.emit_python(path),
              Muro.emit_lean(path),
              Muro.emit_v(path),
              Muro.emit_haskell(path),
              Muro.emit_bend(path),
              Muro.emit_cobol(path),
              Muro.emit_asm(path),
              Muro.emit_mbi(path)
            ] do
          assert {:ok, files} = emit_res

          for file <- List.wrap(files) do
            refute File.read!(file) =~ forbidden_sub
          end
        end

        assert {:error, v_err} = Muro.emit_verilog(path)
        refute v_err =~ "unsupported Buf"
        refute v_err =~ forbidden_sub

        {:ok, loaded} = Muro.Load.file(path)
        book = Muro.Prelude.for_emit(loaded)

        assert Muro.Emit.BufRefuse.offender(book) == nil
        assert {:ok, _} = Muro.Emit.outline(:elixir, book, path)
        assert {:ok, _} = Muro.Emit.C.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.Rust.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.Rattle.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.Zig.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.JS.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.Go.Pure.outline(book)
        assert {:ok, _} = Muro.Emit.Python.outline(book, "app_only")
        assert {:ok, _} = Muro.Emit.Lean.outline(book, path)
      end

      for {path, forbidden_sub} <- [
            {same_unused_u32, "QBufV"},
            {cross_unused_u32, "QBufBase"}
          ] do
        assert :ok = Muro.check_file(path)
        assert {:ok, [v_file]} = Muro.emit_verilog(path)
        refute File.read!(v_file) =~ forbidden_sub
        assert {:ok, [v_file2]} = Muro.emit_verilog(path, explain: true)
        refute File.read!(v_file2) =~ forbidden_sub
      end

      # A same-file run that references <Q>-raw keeps refusing across all 13 non-C backends,
      # Muro.Run.eval, and outline entry points, while C compiles cleanly.
      same_used =
        write_muro!(dir, "same_used.muro", """
        quotient QBufI : Type where
          mkQI : Buf U32 → QBufI
          qiRefl : Π (b : Buf U32) → {mkQI b ≡ mkQI b : QBufI}

        def idRaw : run QBufI-raw → QBufI-raw := λ (q : QBufI-raw) → q
        """)

      assert :ok = Muro.check_file(same_used)
      assert {:ok, [_h, c_used]} = Muro.emit_c(same_used, nif: false)
      assert :ok = cc!(dir, ["-c", Path.basename(c_used)], "same_used.o")

      assert {:error, "elixir: unsupported Buf in QBufI-raw"} =
               Muro.emit_file(same_used, SameUsedQBuf)

      assert {:error, "c:unsupported: run QBufI-raw: Buf"} = Muro.emit_rust(same_used)
      assert {:error, "c:unsupported: run QBufI-raw: Buf"} = Muro.emit_rattle(same_used)
      assert {:error, "c:unsupported: run QBufI-raw: Buf"} = Muro.emit_zig(same_used)
      assert {:error, "c:unsupported: run QBufI-raw: Buf"} = Muro.emit_js(same_used)
      assert {:error, "go: unsupported Buf in QBufI-raw"} = Muro.emit_go(same_used)
      assert {:error, "python: unsupported Buf in QBufI-raw"} = Muro.emit_python(same_used)
      assert {:error, "lean: unsupported Buf in QBufI-raw"} = Muro.emit_lean(same_used)
      assert {:error, "v: unsupported Buf in QBufI-raw"} = Muro.emit_v(same_used)
      assert {:error, "haskell: unsupported Buf in QBufI-raw"} = Muro.emit_haskell(same_used)
      assert {:error, "bend: unsupported Buf in QBufI-raw"} = Muro.emit_bend(same_used)
      assert {:error, "cobol: unsupported Buf in QBufI-raw"} = Muro.emit_cobol(same_used)
      assert {:error, "verilog: unsupported Buf in QBufI-raw"} = Muro.emit_verilog(same_used)
      assert {:error, "mbi:buf in idRaw"} = Muro.emit_mbi(same_used)

      assert {:error, "elixir: unsupported Buf in QBufI-raw"} =
               Muro.Run.eval(same_used, "idRaw", [])

      {:ok, used_loaded} = Muro.Load.file(same_used)
      used_book = Muro.Prelude.for_emit(used_loaded)

      assert Muro.Emit.BufRefuse.offender(used_book) == "QBufI-raw"

      assert {:error, "elixir: unsupported Buf in QBufI-raw"} =
               Muro.Emit.outline(:elixir, used_book, same_used)

      assert {:error, "c:unsupported: run QBufI-raw: Buf"} =
               Muro.Emit.Rust.outline(used_book, "same_used")

      assert {:error, "c:unsupported: run QBufI-raw: Buf"} =
               Muro.Emit.Rattle.outline(used_book, "same_used")

      assert {:error, "c:unsupported: run QBufI-raw: Buf"} =
               Muro.Emit.Zig.outline(used_book, "same_used")

      assert {:error, "c:unsupported: run QBufI-raw: Buf"} =
               Muro.Emit.JS.outline(used_book, "same_used")

      assert {:error, "go: unsupported Buf in QBufI-raw"} =
               Muro.Emit.Go.Pure.outline(used_book)

      assert {:error, "python: unsupported Buf in QBufI-raw"} =
               Muro.Emit.Python.outline(used_book, "same_used")

      assert {:error, "lean: unsupported Buf in QBufI-raw"} =
               Muro.Emit.Lean.outline(used_book, same_used)

      # A user data declaration wrapping <Q>-raw also keeps <Q>-raw live and refused.
      data_used =
        write_muro!(dir, "data_used.muro", """
        quotient QBufD : Type where
          mkQD : Buf U32 → QBufD
          qdRefl : Π (b : Buf U32) → {mkQD b ≡ mkQD b : QBufD}

        data WrapRaw : Type where
          wrapRaw : QBufD-raw → WrapRaw

        def ok : run Nat := 7
        """)

      assert :ok = Muro.check_file(data_used)

      assert {:error, "elixir: unsupported Buf in QBufD-raw"} =
               Muro.emit_file(data_used, DataUsedQBuf)

      assert {:error, "c:unsupported: run QBufD-raw: Buf"} = Muro.emit_rust(data_used)
      assert {:error, "go: unsupported Buf in QBufD-raw"} = Muro.emit_go(data_used)
      assert {:error, "bend: unsupported Buf in QBufD-raw"} = Muro.emit_bend(data_used)
      assert {:error, "verilog: unsupported Buf in QBufD-raw"} = Muro.emit_verilog(data_used)

      assert {:error, "elixir: unsupported Buf in QBufD-raw"} =
               Muro.Run.eval(data_used, "ok", [])

      # Grade (0, ω) on <Q>-raw is erased in Bend (erased_qty: :kernel) and kept in
      # Grade.erase_book backends (erased_qty: :exact).
      grade0_path =
        write_muro!(dir, "grade0_raw.muro", """
        quotient QBufG : Type where
          mkQG : Buf U32 → QBufG
          qgRefl : Π (b : Buf U32) → {mkQG b ≡ mkQG b : QBufG}

        def takeG0 : run Π (q : (0, ω) QBufG-raw) → Nat :=
          λ (q : (0, ω) QBufG-raw) → 7
        """)

      assert :ok = Muro.check_file(grade0_path)
      assert {:ok, [bend_file]} = Muro.emit_bend(grade0_path)
      refute File.read!(bend_file) =~ "QBufG"
      assert {:error, "c:unsupported: run QBufG-raw: Buf"} = Muro.emit_rust(grade0_path)

      assert {:error, "elixir: unsupported Buf in QBufG-raw"} =
               Muro.emit_file(grade0_path, Grade0QBuf)
    end
  end
end
