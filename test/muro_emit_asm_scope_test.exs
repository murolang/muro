defmodule Muro.EmitAsmScopeTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @half_ok_sha "5f68605bf2686a6a1928fc5ebab210e38608cf09c069d8c8448edb9cbeb26f23"

  test "the first out-of-fragment run is named, and --explain lists the rest in book order" do
    book =
      book!("""
      def good : run U8 := toU8 1

      def counted : run Nat := suc 0

      def early : run Unit := tt

      def late : run U64 := bytesLen (bytesCat b"a" b"b")
      """)

    early = "asm:scope: run early: result has layout Unit"
    late = "asm:scope: run late: bytesCat requires a Bytes or Slice result"

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(book, "p", lowering: mode) == {:error, early}

      assert Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true) ==
               {:error, early <> "\n" <> late}
    end
  end

  test "--explain on a string-bearing book returns the c:string refusal, not an asm:scope list" do
    book =
      book!("""
      def hello : run String := "hi"

      def early : run Nat := 0

      def late : run U64 := bytesLen (bytesCat b"a" b"b")
      """)

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(book, "p", lowering: mode) == {:error, "c:string: run hello"}

      assert Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true) ==
               {:error, "c:string: run hello"}
    end
  end

  test "a book inside the fragment is the same file with --explain" do
    book = book!("def good : run U8 := toU8 1\n")

    for mode <- [:alloc, :slots] do
      {:ok, plain} = Muro.Emit.Asm.render(book, "p", lowering: mode)
      {:ok, explained} = Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true)
      assert plain == explained
    end

    half = load!("examples/half_ok.muro")
    {:ok, plain} = Muro.Emit.Asm.render(half, "half_ok")
    {:ok, explained} = Muro.Emit.Asm.render(half, "half_ok", explain: true)
    assert plain == explained
    assert byte_size(plain) == 2071
    assert :crypto.hash(:sha256, plain) |> Base.encode16(case: :lower) == @half_ok_sha
  end

  test "--explain does not change a skipped file" do
    book =
      book!("""
      def has : run Π (n : U8) → U8 :=
        λ (n : U8) → addi n (toU8 1)

      def wrap : run Unit := tt
      """)

    {{:ok, plain}, err} = render_io(book, skip_unsupported: true)
    {{:ok, explained}, explained_err} = render_io(book, skip_unsupported: true, explain: true)
    assert plain == explained
    assert err == explained_err
    assert err == "asm: skipped wrap: asm:scope: run wrap: result has layout Unit\n"
  end

  test "a Nat run in a protocol book is a checked word on both images" do
    book =
      book!("""
      def good : run U8 := toU8 1

      def head : run Π (n : Nat) → U8 :=
        λ (n : Nat) →
          match n motive (λ _ → U8)
            | 0 => toU8 0
            | suc _ => toU8 1

      data Box : Type where
        box : Π (n : Nat) → Box

      def get : run Π (b : Box) → Nat :=
        λ (b : Box) →
          match b motive (λ _ → Nat)
            | box n => n
      """)

    for mode <- [:alloc, :slots] do
      assert {:ok, source} = Muro.Emit.Asm.render(book, "p", lowering: mode)
      assert source =~ ".global head\n"
      assert source =~ ".global get\n"
      refute source =~ "arena"
      refute source =~ "muro_suc"
    end
  end

  test "each layout refusal names the parameter or the result" do
    assert_both(
      """
      unboxed data Two : Type where
        two : Π (+ a : U8) → Π (+ b : U8) → Two

      def fstTwo : run Π (p : Two × U8) → U8 :=
        λ (p : Two × U8) → let (_, b) = p in b
      """,
      "asm:scope: run fstTwo: parameter p unboxed value Two does not fit in a 64-bit slot"
    )

    assert_both(
      "def u : run Unit := tt\n",
      "asm:scope: run u: result has layout Unit"
    )
  end

  test "each data refusal names the type and the field that failed" do
    assert_both(
      """
      unboxed data Cell : Type where
        one : Π (n : U64) → Cell
        two : Π (n : U64) → Cell

      def tag : run Π (c : Cell) → U64 :=
        λ (c : Cell) →
          match c motive (λ _ → U64)
            | one n => n
            | two n => n
      """,
      "asm:scope: run tag: parameter c type Cell has 2 constructors"
    )

    assert_both(
      """
      unboxed data Cell : Type where
        one : Π (n : U64) → Cell
        two : Π (n : U64) → Cell

      def mk : run Cell := one (toU64 1)
      """,
      "asm:scope: run mk: result type Cell has 2 constructors"
    )

    assert_both(
      """
      data Hold : Type where
        hold : Π (- n : U64) → Π (+ m : U64) → Hold

      def read : run Π (h : Hold) → U64 :=
        λ (h : Hold) →
          match h motive (λ _ → U64)
            | hold _ m => m
      """,
      "asm:scope: run read: parameter h type Hold has an erased field n"
    )

    assert_both(
      """
      data Box : Type where
        box : Π (n : Unit) → Box

      def get : run Π (b : Box) → U8 :=
        λ (b : Box) →
          match b motive (λ _ → U8)
            | box _ => toU8 0
      """,
      "asm:scope: run get: parameter b field n of Box has layout Unit"
    )
  end

  test "an enum of more than 256 constructors names the count" do
    ctors = Enum.map_join(0..256, "\n", &"  c#{&1} : Big")

    assert_both(
      """
      data Big : Type where
      #{ctors}

      def tag : run Π (_b : Big) → U8 :=
        λ (_b : Big) → toU8 0
      """,
      "asm:scope: run tag: parameter _b type Big has 257 constructors"
    )
  end

  test "an Opt whose payload is not one word, U64, or I64 names that payload" do
    assert_both(
      """
      def peek : run Π (o : Opt (U8 × U8)) → U8 :=
        λ (o : Opt (U8 × U8)) →
          match o motive (λ _ → U8)
            | wsome _ => toU8 1
            | wnone => toU8 0
      """,
      "asm:scope: run peek: parameter o has Opt of a pair, which has no protocol layout"
    )
  end

  test "each body construct names the operation that has no lowering" do
    assert_both(
      "def late : run U64 := bytesLen (bytesCat b\"a\" b\"b\")\n",
      "asm:scope: run late: bytesCat requires a Bytes or Slice result"
    )

    assert_both(
      """
      def bitI : run Π (n : I64) → U8 :=
        λ (n : I64) →
          match (toNat n) motive (λ _ → U8)
            | 0 => toU8 0
            | suc _ => toU8 1
      """,
      "asm:scope: run bitI: toNat has no Cortex-M0 lowering"
    )

    assert_both(
      """
      def c : run Π (+ n : U64) → Π (+ m : U64) → Opt U64 :=
        λ (+ n : U64) → λ (+ m : U64) → addc n m
      """,
      "asm:scope: run c: U64 checked addition has no Cortex-M0 lowering"
    )

    assert_both(
      """
      def w : run Π (n : U64) → I64 :=
        λ (n : U64) → toI64 (toNat n)
      """,
      "asm:scope: run w: I64 of an open Nat has no Cortex-M0 lowering"
    )

    for {width, builder} <- [
          {"U8", "shli"},
          {"U32", "shri"},
          {"U64", "shli"},
          {"I64", "shri"}
        ] do
      assert_both(
        """
        def sh : run Π (+ n : #{width}) → #{width} :=
          λ (+ n : #{width}) → #{builder} n (toNat n)
        """,
        "asm:scope: run sh: #{width} shift amount is not a closed numeral"
      )
    end
  end

  test "sliceUncons names that run, while imported Maybe runs lower in heap mode" do
    book =
      book!("""
      import "std:maybe.muro"

      def peel : run Π (s : Slice) → U8 :=
        λ (s : Slice) →
          match (sliceUncons s) motive (λ _ → U8)
            | nothing => toU8 0
            | just _ => toU8 1

      def u : run Unit := tt
      """)

    peel = "asm:scope: run peel: sliceUncons has no Cortex-M0 lowering"
    unit = "asm:scope: run u: result has layout Unit"

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(book, "p", lowering: mode) == {:error, peel}

      assert Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true) ==
               {:error, peel <> "\n" <> unit}
    end
  end

  test "the slots Nat image names a frame past 508 bytes" do
    nested = Enum.reduce(1..130, "0", fn _, acc -> "id (#{acc})" end)

    book =
      book!("""
      def id : run Π (n : Nat) → Nat :=
        λ (n : Nat) → n

      def deep : run Nat :=
        #{nested}
      """)

    assert {:ok, _} = Muro.Emit.Asm.render(book, "p", lowering: :alloc)

    assert Muro.Emit.Asm.render(book, "p", lowering: :slots) ==
             {:error, "asm:scope: run deep: frame is 524 bytes, past 508"}
  end

  test "mix muro.emit --explain lists every run, and other backends refuse the flag" do
    dir = tmp_dir()
    path = Path.join(dir, "order.muro")

    File.write!(path, """
    def counted : run Nat := 0
    def early : run Unit := tt
    def late : run U64 := bytesLen (bytesCat b"a" b"b")
    """)

    assert_raise Mix.Error,
                 "asm:scope: run early: result has layout Unit\nasm:scope: run late: bytesCat requires a Bytes or Slice result",
                 fn ->
                   Mix.Tasks.Muro.Emit.run([path, "--backend", "asm", "--explain"])
                 end

    refute File.exists?(Path.join(dir, "order.s"))

    assert_raise Mix.Error,
                 "--explain is only valid with --backend asm or --backend verilog",
                 fn ->
                   Mix.Tasks.Muro.Emit.run([path, "--explain"])
                 end

    assert_raise Mix.Error,
                 "--explain is only valid with --backend asm or --backend verilog",
                 fn ->
                   Mix.Tasks.Muro.Emit.run([path, "--backend", "c", "--explain"])
                 end
  end

  test "scope refusal on large wide-integer book fails fast before lowering and allocation" do
    wide_book = load!("examples/rl_halfcheetah_wide.muro")
    expected_first = "asm:scope: run u128ShlK: U32 shift amount is not a closed numeral"

    expected_explain =
      expected_first <> "\nasm:scope: run u128ShrK: U32 shift amount is not a closed numeral"

    for mode <- [:alloc, :slots] do
      t0 = System.monotonic_time(:millisecond)
      res = Muro.Emit.Asm.render(wide_book, "rl_halfcheetah_wide", lowering: mode)
      elapsed = System.monotonic_time(:millisecond) - t0
      assert res == {:error, expected_first}
      assert elapsed < 10_000, "expected fast ASM refusal (#{mode}), took #{elapsed} ms"

      t1 = System.monotonic_time(:millisecond)

      res_explain =
        Muro.Emit.Asm.render(wide_book, "rl_halfcheetah_wide", lowering: mode, explain: true)

      elapsed_explain = System.monotonic_time(:millisecond) - t1
      assert res_explain == {:error, expected_explain}

      assert elapsed_explain < 10_000,
             "expected fast ASM --explain refusal (#{mode}), took #{elapsed_explain} ms"
    end
  end

  test "fast scope check preserves book order when an earlier body error precedes a later shift or signature error" do
    book =
      book!("""
      def okFun : run Π (+ a : U64) → Π (+ b : U64) → U64 :=
        λ (+ a : U64) → λ (+ b : U64) → addi a b

      def earlyBody : run U64 := bytesLen (bytesCat b"a" b"b")

      def lateShift : run Π (+ n : U32) → U32 :=
        λ (+ n : U32) → shli n (toNat n)

      def lateSig : run Unit := tt
      """)

    early = "asm:scope: run earlyBody: bytesCat requires a Bytes or Slice result"
    shift = "asm:scope: run lateShift: U32 shift amount is not a closed numeral"
    sig = "asm:scope: run lateSig: result has layout Unit"

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(book, "p", lowering: mode) == {:error, early}

      assert Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true) ==
               {:error, Enum.join([early, shift, sig], "\n")}
    end
  end

  defp assert_both(src, reason) do
    book = book!(src)

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(book, "p", lowering: mode) == {:error, reason}
      assert Muro.Emit.Asm.render(book, "p", lowering: mode, explain: true) == {:error, reason}
    end
  end

  defp load!(path) do
    case Muro.Load.file(path, []) do
      {:ok, book} -> book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      {:error, msg} -> flunk(msg)
    end
  end

  defp book!(src) do
    dir = tmp_dir()
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    load!(path)
  end

  defp render_io(book, opts) do
    parent = self()

    err =
      capture_io(:stderr, fn ->
        send(parent, {:out, Muro.Emit.Asm.render(book, "p", opts)})
      end)

    assert_received {:out, result}
    {result, err}
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_scope_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
