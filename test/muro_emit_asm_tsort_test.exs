defmodule Muro.EmitAsmTsortTest do
  use ExUnit.Case, async: false

  import Bitwise
  import ExUnit.CaptureIO

  @linker """
  ENTRY(Reset_Handler)

  MEMORY
  {
    FLASH (rx) : ORIGIN = 0x00000000, LENGTH = 256K
    RAM (rwx)  : ORIGIN = 0x20000000, LENGTH = 16K
  }

  SECTIONS
  {
    .text : {
      KEEP(*(.vectors))
      *(.text*)
      *(.rodata*)
      . = ALIGN(4);
    } > FLASH

    .bss : {
      . = ALIGN(4);
      __bss_start = .;
      *(.bss*)
      *(COMMON)
      . = ALIGN(4);
      __bss_end = .;
    } > RAM

    _stack_top = ORIGIN(RAM) + LENGTH(RAM);
  }
  """

  @tsort_cases [
    {"empty", ""},
    {"blanks", "   \t\n\n  "},
    {"odd_one", "a\n"},
    {"odd_three", "a b c\n"},
    {"self_loop", "a a\n"},
    {"chain", "a b\nb c\n"},
    {"dup_arc", "a b\na b\n"},
    {"reverse_order", "b c\na b\n"},
    {"diamond", "a b\na c\nb d\nc d\n"},
    {"cycle2", "a b\nb a\n"},
    {"cycle_and_free", "a b\nb c\nc a\nd d\n"},
    {"ctrl_chars", "  a\tb \r\n c\vd  \n"},
    {"words", "alpha beta\nbeta gamma\ngamma delta\n"},
    {"five_chain", "a b\nb c\nc d\nd e\n"}
  ]

  test "examples/tsort.muro matches Muro.IR.Eval on Cortex-M0 QEMU in both lowerings" do
    {:ok, book} = Muro.Load.file("examples/tsort.muro")
    {:ok, funs} = Muro.IR.elaborate(book)

    expected =
      Enum.map_join(@tsort_cases, "\n", fn {_name, input} ->
        {:ok, ans} = Muro.IR.Eval.call(funs, "tsort", [ir_bytes_list(input)], fuel: 1_000_000)
        format_ir_answer(ans)
      end) <> "\n"

    for mode <- [:alloc, :slots] do
      dir = tmp_dir()
      {:ok, src} = Muro.Emit.Asm.render(book, "tsort", lowering: mode)
      assert src =~ ".global tsort\n"
      assert src =~ ".global muro_alloc\n"
      assert src =~ ".global muro_reset\n"
      assert src =~ ".global muro_arena_init\n"
      refute src =~ "IsEven"

      File.write!(Path.join(dir, "tsort.s"), src)
      assemble!(dir, "tsort.s")
      assert nm!(dir, ["-u", "tsort.o"]) == ""

      out = run_tsort_qemu!(dir, "tsort", @tsort_cases, "")
      assert out == expected, "mode=#{mode}\ngot:\n#{out}\nexpected:\n#{expected}"
    end
  end

  test "muro_arena_init uses a host buffer and traps on OOM, null, or misaligned buffer" do
    {:ok, book} = Muro.Load.file("examples/tsort.muro")
    {:ok, funs} = Muro.IR.elaborate(book)
    {:ok, ans} = Muro.IR.Eval.call(funs, "tsort", [ir_bytes_list("a b\nb c\n")], fuel: 1_000_000)
    expected_ok = format_ir_answer(ans) <> "\n"

    for mode <- [:alloc, :slots] do
      dir = tmp_dir()
      {:ok, src} = Muro.Emit.Asm.render(book, "tsort", lowering: mode)
      File.write!(Path.join(dir, "tsort.s"), src)
      assemble!(dir, "tsort.s")

      # 1. Host-supplied 4096-byte buffer succeeds on "a b\nb c\n".
      ok_out =
        run_custom_qemu!(
          dir,
          "tsort",
          """
            push {lr}
            ldr r0, =host_buf
            ldr r1, =4096
            bl muro_arena_init
            ldr r0, =case_in
            ldr r1, =case_in_end
            bl run_case
            pop {pc}
          """,
          extra_rodata: """
          .align 2
          case_in:
            .ascii "a b\\nb c\\n"
          case_in_end:
          """,
          extra_bss: """
          .align 2
          host_buf:
            .space 4096
          """,
          include_tsort_runner: true
        )

      assert ok_out == expected_ok

      # 2. Tiny 64-byte arena triggers OOM trap inside tsort.
      oom_out =
        run_custom_qemu!(
          dir,
          "tsort",
          """
            push {lr}
            ldr r0, =host_buf
            movs r1, #64
            bl muro_arena_init
            ldr r0, =case_in
            ldr r1, =case_in_end
            bl run_case
            pop {pc}
          """,
          extra_rodata: """
          .align 2
          case_in:
            .ascii "a b\\nb c\\n"
          case_in_end:
          """,
          extra_bss: """
          .align 2
          host_buf:
            .space 128
          """,
          include_tsort_runner: true
        )

      assert oom_out == "TRAP\n"

      # 3. Null pointer to muro_arena_init traps.
      null_out =
        run_custom_qemu!(
          dir,
          "tsort",
          """
            push {lr}
            movs r0, #0
            ldr r1, =1024
            bl muro_arena_init
            pop {pc}
          """
        )

      assert null_out == "TRAP\n"

      # 4. Misaligned pointer to muro_arena_init traps.
      mis_out =
        run_custom_qemu!(
          dir,
          "tsort",
          """
            push {lr}
            ldr r0, =host_buf
            adds r0, #1
            ldr r1, =1024
            bl muro_arena_init
            pop {pc}
          """,
          extra_bss: """
          .align 2
          host_buf:
            .space 1024
          """
        )

      assert mis_out == "TRAP\n"

      # 5. muro_alloc rounds non-multiple-of-4 sizes up to keep 4-byte alignment.
      align_out =
        run_custom_qemu!(
          dir,
          "tsort",
          """
            push {r4, lr}
            bl muro_reset
            movs r0, #5
            bl muro_alloc
            movs r4, r0
            movs r0, #4
            bl muro_alloc
            subs r0, r0, r4
            bl print_u32
            pop {r4, pc}
          """
        )

      assert align_out == "8\n"
    end
  end

  test "examples/list.muro, pair.muro, and tree.muro match Muro.IR.Eval on QEMU in both lowerings" do
    for mode <- [:alloc, :slots] do
      # list.muro: length(ones2) == 2, fromMaybe(99, lookup(1, ones2)) == 1, fromMaybe(99, lookup(5, ones2)) == 99
      dir = tmp_dir()
      {:ok, list_book} = Muro.Load.file("examples/list.muro")
      {:ok, list_src} = Muro.Emit.Asm.render(list_book, "list", lowering: mode)
      File.write!(Path.join(dir, "list.s"), list_src)
      assemble!(dir, "list.s")
      assert nm!(dir, ["-u", "list.o"]) == ""

      list_out =
        run_custom_qemu!(
          dir,
          "list",
          """
            push {r4, lr}
            bl muro_reset
            bl ones2
            movs r4, r0
            movs r0, r4
            bl length
            bl print_u32
            movs r0, #1
            movs r1, #0
            movs r2, r4
            bl lookup
            movs r2, r0
            movs r0, #99
            movs r1, #0
            bl fromMaybe
            bl print_u32
            movs r0, #5
            movs r1, #0
            movs r2, r4
            bl lookup
            movs r2, r0
            movs r0, #99
            movs r1, #0
            bl fromMaybe
            bl print_u32
            pop {r4, pc}
          """
        )

      assert list_out == "2\n1\n99\n"

      # pair.muro: three() == 3, swap(10, 25) -> (25, 10)
      pdir = tmp_dir()
      {:ok, pair_book} = Muro.Load.file("examples/pair.muro")
      {:ok, pair_src} = Muro.Emit.Asm.render(pair_book, "pair", lowering: mode)
      File.write!(Path.join(pdir, "pair.s"), pair_src)
      assemble!(pdir, "pair.s")
      assert nm!(pdir, ["-u", "pair.o"]) == ""

      pair_out =
        run_custom_qemu!(
          pdir,
          "pair",
          """
            push {r4, lr}
            bl muro_reset
            bl three
            bl print_u32
            movs r0, #16
            bl muro_alloc
            movs r4, r0
            movs r1, #10
            str r1, [r4, #0]
            movs r1, #0
            str r1, [r4, #4]
            movs r1, #25
            str r1, [r4, #8]
            movs r1, #0
            str r1, [r4, #12]
            movs r0, r4
            bl swap
            movs r4, r0
            ldr r0, [r4, #0]
            bl print_u32
            ldr r0, [r4, #8]
            bl print_u32
            pop {r4, pc}
          """
        )

      assert pair_out == "3\n25\n10\n"

      # tree.muro: size(t2()) == 2
      tdir = tmp_dir()
      {:ok, tree_book} = Muro.Load.file("examples/tree.muro")
      {:ok, tree_src} = Muro.Emit.Asm.render(tree_book, "tree", lowering: mode)
      File.write!(Path.join(tdir, "tree.s"), tree_src)
      assemble!(tdir, "tree.s")
      assert nm!(tdir, ["-u", "tree.o"]) == ""

      tree_out =
        run_custom_qemu!(
          tdir,
          "tree",
          """
            push {lr}
            bl muro_reset
            bl t2
            bl size
            bl print_u32
            pop {pc}
          """
        )

      assert tree_out == "2\n"
    end
  end

  test "pinned NatPrim compare, max, min, and minus match Muro.IR.Eval across 64-bit boundaries" do
    src_book = """
    import "std:le.muro"
    import "std:ord.muro"

    def cmpTag : run Π (a : Nat) → Π (b : Nat) → U8 :=
      λ (a : Nat) → λ (b : Nat) →
        match (compare a b) motive (λ _ → U8)
          | lt => toU8 0
          | eq => toU8 1
          | gt => toU8 2

    def runMax : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → max a b

    def runMin : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → min a b

    def runMinus : run Π (a : Nat) → Π (b : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → minus a b
    """

    book = book!(src_book)
    {:ok, funs} = Muro.IR.elaborate(book)

    pairs = [
      {0, 0},
      {0, 1},
      {1, 0},
      {42, 42},
      {0xFFFF_FFFF, 0x1_0000_0000},
      {0x1_0000_0000, 0xFFFF_FFFF},
      {0x1_0000_0005, 0x1_0000_0003},
      {0x1_0000_0003, 0x1_0000_0005},
      {0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF},
      {0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFE},
      {0x0000_0001_0000_0000, 0x0000_0002_0000_0000}
    ]

    expected =
      Enum.map_join(pairs, "", fn {a, b} ->
        if a <= 100 and b <= 100 do
          {:ok, {:word, :u8, c_ir}} =
            Muro.IR.Eval.call(funs, "cmpTag", [{:nat, a}, {:nat, b}], fuel: 100_000)

          {:ok, {:nat, mx_ir}} =
            Muro.IR.Eval.call(funs, "runMax", [{:nat, a}, {:nat, b}], fuel: 100_000)

          {:ok, {:nat, mn_ir}} =
            Muro.IR.Eval.call(funs, "runMin", [{:nat, a}, {:nat, b}], fuel: 100_000)

          {:ok, {:nat, df_ir}} =
            Muro.IR.Eval.call(funs, "runMinus", [{:nat, a}, {:nat, b}], fuel: 100_000)

          assert c_ir ==
                   cond(
                     do: (
                       a < b -> 0
                       a == b -> 1
                       true -> 2
                     )
                   )

          assert mx_ir == max(a, b)
          assert mn_ir == min(a, b)
          assert df_ir == max(a - b, 0)
        end

        c =
          cond do
            a < b -> 0
            a == b -> 1
            true -> 2
          end

        "#{c} #{hex64(max(a, b))} #{hex64(min(a, b))} #{hex64(max(a - b, 0))}\n"
      end)

    calls =
      pairs
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {{a, b}, i} ->
        alo = a &&& 0xFFFF_FFFF
        ahi = a >>> 32 &&& 0xFFFF_FFFF
        blo = b &&& 0xFFFF_FFFF
        bhi = b >>> 32 &&& 0xFFFF_FFFF

        """
          ldr r0, =#{alo}
          ldr r1, =#{ahi}
          ldr r2, =#{blo}
          ldr r3, =#{bhi}
          bl cmpTag
          adds r0, #48
          bl putc
          movs r0, #32
          bl putc
          ldr r0, =#{alo}
          ldr r1, =#{ahi}
          ldr r2, =#{blo}
          ldr r3, =#{bhi}
          bl runMax
          bl print_hex64
          movs r0, #32
          bl putc
          ldr r0, =#{alo}
          ldr r1, =#{ahi}
          ldr r2, =#{blo}
          ldr r3, =#{bhi}
          bl runMin
          bl print_hex64
          movs r0, #32
          bl putc
          ldr r0, =#{alo}
          ldr r1, =#{ahi}
          ldr r2, =#{blo}
          ldr r3, =#{bhi}
          bl runMinus
          bl print_hex64
          movs r0, #10
          bl putc
          b .Lnp_next_#{i}
          .ltorg
        .Lnp_next_#{i}:
        """
      end)

    for mode <- [:alloc, :slots] do
      dir = tmp_dir()
      {:ok, asm} = Muro.Emit.Asm.render(book, "natprim", lowering: mode)
      # Pinned NatPrim book stays zero-heap (no arena emitted).
      refute asm =~ "arena"
      File.write!(Path.join(dir, "natprim.s"), asm)
      assemble!(dir, "natprim.s")
      assert nm!(dir, ["-u", "natprim.o"]) == ""

      out =
        run_custom_qemu!(
          dir,
          "natprim",
          """
            push {lr}
          #{calls}
            pop {pc}
          """,
          include_hex64: true
        )

      assert out == expected, "mode=#{mode}\ngot:\n#{out}\nexpected:\n#{expected}"
    end
  end

  test "boxed data with memory fields, opaque match coercion, and sliceFold to List run on QEMU" do
    book =
      book!("""
      import "std:list.muro"
      import "std:bool.muro"

      unboxed data Pair64 : Type where
        pair64 : Π (+ lo : U64) → Π (+ hi : U64) → Pair64

      data Envelope : Type where
        empty : Envelope
        carry : Π (+ tag : U8) → Π (+ p : Pair64) → Π (+ opt : Opt U64) → Envelope

      def makeEnv : run Π (+ x : U64) → Envelope :=
        λ (+ x : U64) → carry (toU8 7) (pair64 x (addi x (toU64 1))) (wsome (addi x (toU64 2)))

      def readEnv : run Π (+ e : Envelope) → U64 :=
        λ (+ e : Envelope) →
          match e motive (λ _ → U64)
            | empty => toU64 0
            | carry t p o =>
                addi
                  (asU64 t)
                  (addi
                    (match p motive (λ _ → U64) | pair64 a b => addi a b)
                    (match o motive (λ _ → U64) | wsome v => v | wnone => toU64 0))

      def addNat : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) →
          match n motive (λ _ → Nat)
            | 0 => m
            | suc p => suc (addNat p m)

      def toList : run Π (+ s : Slice) → List Nat :=
        λ (+ s : Slice) →
          sliceFold (List Nat) nil (λ (b : U8) → λ (_rest : Slice) → λ (acc : List Nat) → cons (toNat b) acc) s

      def sumBytes : run Π (xs : List Nat) → Nat :=
        λ (xs : List Nat) →
          match xs motive (λ _ → Nat)
            | nil => 0
            | cons b rest => addNat b (sumBytes rest)

      def checkSliceSum : run Nat :=
        sumBytes (toList b"ABC")

      def checkEnv : run U64 :=
        readEnv (makeEnv (toU64 10))

      def pickNat : run Π (m : Maybe Nat) → Nat :=
        λ (m : Maybe Nat) → fromMaybe Nat 99 m

      def pickBool : run Π (m : Maybe Bool) → Bool :=
        λ (m : Maybe Bool) → fromMaybe Bool false m

      def pickBoolU8 : run Π (m : Maybe Bool) → U8 :=
        λ (m : Maybe Bool) →
          match (pickBool m) motive (λ _ → U8)
            | true => toU8 1
            | false => toU8 0

      def bigJust : run Maybe Nat := just 4886718345
      def trueJust : run Maybe Bool := just true
      """)

    for mode <- [:alloc, :slots] do
      dir = tmp_dir()
      {:ok, asm} = Muro.Emit.Asm.render(book, "combo", lowering: mode)
      File.write!(Path.join(dir, "combo.s"), asm)
      assemble!(dir, "combo.s")
      assert nm!(dir, ["-u", "combo.o"]) == ""

      # checkEnv = 40; checkSliceSum = 198; pickNat(bigJust) = 0x0000000123456789; pickBoolU8(trueJust) = 1
      out =
        run_custom_qemu!(
          dir,
          "combo",
          """
            push {lr}
            bl muro_reset
            bl checkEnv
            bl print_u32
            bl checkSliceSum
            bl print_u32
            bl bigJust
            bl pickNat
            bl print_hex64
            movs r0, #10
            bl putc
            bl trueJust
            bl pickBoolU8
            bl print_u32
            pop {pc}
          """,
          include_hex64: true
        )

      assert out == "40\n198\n0000000123456789\n1\n"
    end
  end

  test "mix muro.emit --backend asm emits examples/tsort.muro and assembles cleanly" do
    dir = tmp_dir()
    dst = Path.join(dir, "tsort.muro")
    File.cp!("examples/tsort.muro", dst)

    capture_io(fn ->
      Mix.Tasks.Muro.Emit.run([dst, "--backend", "asm"])
    end)

    s_path = Path.join(dir, "tsort.s")
    assert File.regular?(s_path)
    assemble!(dir, "tsort.s")
    assert nm!(dir, ["-u", "tsort.o"]) == ""
  end

  test "prefix and skip_unsupported work on heap books and preserve zero-heap when heap runs are skipped" do
    # 1. Prefixed tsort.muro assembles, has every defined symbol prefixed, and runs on QEMU.
    {:ok, tsort_book} = Muro.Load.file("examples/tsort.muro")
    {:ok, funs} = Muro.IR.elaborate(tsort_book)
    {:ok, ans} = Muro.IR.Eval.call(funs, "tsort", [ir_bytes_list("a b\nb c\n")], fuel: 1_000_000)
    expected = format_ir_answer(ans) <> "\n"

    dir = tmp_dir()
    {:ok, prefixed} = Muro.Emit.Asm.render(tsort_book, "tsort", prefix: "ts_")
    assert prefixed =~ ".global ts_tsort\n"
    assert prefixed =~ ".global ts_muro_alloc\n"
    assert prefixed =~ ".global ts_muro_reset\n"
    assert prefixed =~ ".global ts_muro_arena_init\n"
    assert prefixed =~ "ts_arena:\n"
    refute prefixed =~ ~r/(?m)^tsort:/
    refute prefixed =~ ~r/(?m)^muro_alloc:/

    File.write!(Path.join(dir, "tsort.s"), prefixed)
    assemble!(dir, "tsort.s")
    assert nm!(dir, ["-u", "tsort.o"]) == ""

    out = run_tsort_qemu!(dir, "tsort", [{"chain", "a b\nb c\n"}], "ts_")
    assert out == expected

    # 2. Zero-heap book + skipped run mentioning boxed data stays zero-heap (no arena).
    mixed_zero =
      book!("""
      data Box2 : Type where
        ba : Π (n : Nat) → Box2
        bb : Box2

      def add1 : run Π (n : U8) → U8 :=
        λ (n : U8) → addi n (toU8 1)

      def bad : run Π (x : Box2) → Unit :=
        λ (_x : Box2) → tt
      """)

    {res_zero, err_zero} =
      with_io(:stderr, fn ->
        Muro.Emit.Asm.render(mixed_zero, "mz", skip_unsupported: true)
      end)

    assert {:ok, mz_src} = res_zero
    assert err_zero =~ "asm: skipped bad:"
    assert mz_src =~ ".global add1\n"
    refute mz_src =~ "muro_alloc"
    refute mz_src =~ "arena"

    # 3. Boxed book + skipped Unit run emits boxed runs with arena.
    mixed_heap =
      book!("""
      import "std:maybe.muro"

      def keepJust : run Π (n : Nat) → Maybe Nat :=
        λ (n : Nat) → just n

      def bad : run Unit := tt
      """)

    {res_heap, err_heap} =
      with_io(:stderr, fn ->
        Muro.Emit.Asm.render(mixed_heap, "mh", skip_unsupported: true)
      end)

    assert {:ok, mh_src} = res_heap
    assert err_heap =~ "asm: skipped bad:"
    assert mh_src =~ ".global keepJust\n"
    assert mh_src =~ ".global muro_alloc\n"

    # 4. Boxed data with >256 constructors is refused by name.
    ctors = Enum.map_join(0..256, "\n", &"  b#{&1} : Π (n : U8) → BigBox")

    big_box =
      book!("""
      data BigBox : Type where
      #{ctors}

      def takeBig : run Π (x : BigBox) → U8 :=
        λ (x : BigBox) → toU8 0
      """)

    for mode <- [:alloc, :slots] do
      assert Muro.Emit.Asm.render(big_box, "big", lowering: mode) ==
               {:error, "asm:scope: run takeBig: parameter x type BigBox has 257 constructors"}
    end
  end

  test "skip keeps the heap refusal for a zero-heap Opt of a flat Cell" do
    # wrapOpt fits the zero-heap image. pairU8 forces the heap image, where
    # Opt of a boxed Cell has no protocol layout. The skip text is that
    # sentence, and a kept caller repeats it.
    reason = "asm:scope: run wrapOpt: result has Opt of Cell, which has no protocol layout"

    alone =
      book!("""
      data Cell : Type where
        cell : Π (n : U8) → Cell

      def wrapOpt : run Π (n : U8) → Opt Cell :=
        λ (n : U8) → wsome (cell n)
      """)

    mixed =
      book!("""
      data Cell : Type where
        cell : Π (n : U8) → Cell

      def wrapOpt : run Π (n : U8) → Opt Cell :=
        λ (n : U8) → wsome (cell n)

      def pairU8 : run Π (a : U8) → Π (b : U8) → U8 × U8 :=
        λ (a : U8) → λ (b : U8) → (a, b)
      """)

    caller =
      book!("""
      data Cell : Type where
        cell : Π (n : U8) → Cell

      def wrapOpt : run Π (n : U8) → Opt Cell :=
        λ (n : U8) → wsome (cell n)

      def pairU8 : run Π (a : U8) → Π (b : U8) → U8 × U8 :=
        λ (a : U8) → λ (b : U8) → (a, b)

      def useOpt : run Π (n : U8) → U8 :=
        λ (n : U8) →
          match (wrapOpt n) motive (λ _ → U8)
            | wsome c => (match c motive (λ _ → U8) | cell x => x)
            | wnone => toU8 0
      """)

    for mode <- [:alloc, :slots] do
      assert {:ok, alone_src} = Muro.Emit.Asm.render(alone, "cell", lowering: mode)
      assert alone_src =~ ".global wrapOpt\n"
      refute alone_src =~ "muro_alloc"
      refute alone_src =~ "arena"

      assert Muro.Emit.Asm.render(mixed, "mix", lowering: mode) == {:error, reason}

      {res, err} =
        with_io(:stderr, fn ->
          Muro.Emit.Asm.render(mixed, "mix", lowering: mode, skip_unsupported: true)
        end)

      assert {:ok, src} = res
      assert src =~ "@ skipped: wrapOpt: #{reason}\n"
      assert err =~ "asm: skipped wrapOpt: #{reason}\n"
      refute src =~ "outside the Cortex-M0 fragment"
      refute err =~ "outside the Cortex-M0 fragment"
      assert src =~ ".global pairU8\n"
      refute src =~ ~r/(?m)^wrapOpt:/
      assert src =~ "muro_alloc"

      assert Muro.Emit.Asm.render(caller, "call", lowering: mode, skip_unsupported: true) ==
               {:error, "asm: useOpt uses wrapOpt, skipped: #{reason}"}
    end
  end

  test "opaque U8 in sliceUntil/sliceAfter and bytesCat with pairs run on QEMU with sound bounds" do
    book =
      book!("""
      import "std:maybe.muro"

      def cutUntil : run Π (m : Maybe U8) → Π (+ s : Slice) → Slice :=
        λ (m : Maybe U8) → λ (+ s : Slice) → sliceUntil s (fromMaybe U8 (toU8 0) m)

      def cutAfter : run Π (m : Maybe U8) → Π (+ s : Slice) → Slice :=
        λ (m : Maybe U8) → λ (+ s : Slice) → sliceAfter s (fromMaybe U8 (toU8 0) m)

      def colonMaybe : run Maybe U8 := just (toU8 58)

      def ign : run Π (+ x : U8) → Bytes :=
        λ (+ _x : U8) → bytesCat b"x" b"y"

      def pairCat : run Bytes :=
        let (a, b) = (b"ab", b"cd") in
        bytesCat a b

      def pairScratch : run Bytes :=
        ign (let (_s, u) = (bytesCat b"12345678" b"abcdefgh", toU8 1) in u)
      """)

    for mode <- [:alloc, :slots] do
      dir = tmp_dir()
      {:ok, asm} = Muro.Emit.Asm.render(book, "opbcat", lowering: mode)
      notes = Muro.Emit.AsmBcat.buffer_notes(asm)
      assert "asm: buffer pairCat: at most 4 bytes" in notes
      assert "asm: buffer pairScratch: at most 18 bytes (output at most 2 bytes)" in notes

      File.write!(Path.join(dir, "opbcat.s"), asm)
      assemble!(dir, "opbcat.s")
      assert nm!(dir, ["-u", "opbcat.o"]) == ""

      out =
        run_custom_qemu!(
          dir,
          "opbcat",
          """
            push {r4, r5, lr}
            bl muro_reset
            bl colonMaybe
            movs r4, r0
            movs r0, r4
            ldr r1, =sample_str
            movs r2, #7
            bl cutUntil
            bl print_slice
            movs r0, r4
            ldr r1, =sample_str
            movs r2, #7
            bl cutAfter
            bl print_slice
            ldr r0, =out_buf
            movs r1, #4
            bl pairCat
            bl print_slice
            ldr r0, =out_buf
            movs r1, #18
            bl pairScratch
            bl print_slice
            pop {r4, r5, pc}

          .align 2
          .type print_slice, %function
          .thumb_func
          print_slice:
            push {r4, r5, lr}
            movs r4, r0
            movs r5, r1
          .Lps_loop:
            cmp r5, #0
            beq .Lps_done
            ldrb r0, [r4]
            adds r4, #1
            subs r5, #1
            bl putc
            b .Lps_loop
          .Lps_done:
            movs r0, #10
            bl putc
            pop {r4, r5, pc}
          """,
          extra_rodata: """
          .align 2
          sample_str:
            .ascii "abc:def"
          """,
          extra_bss: """
          .align 2
          out_buf:
            .space 32
          """
        )

      assert out == "abc\ndef\nabcd\nxy\n", "mode=#{mode}\ngot:\n#{out}"
    end
  end

  # -- helpers ------------------------------------------------------------

  defp ir_bytes_list(str) do
    str
    |> :binary.bin_to_list()
    |> Enum.reverse()
    |> Enum.reduce({:con, "List", "nil", []}, fn b, acc ->
      {:con, "List", "cons", [{:nat, b}, acc]}
    end)
  end

  defp decode_ir_list({:con, "List", "nil", []}), do: []
  defp decode_ir_list({:con, "List", "cons", [h, t]}), do: [h | decode_ir_list(t)]

  defp format_ir_answer({:con, "Answer", "badOdd", []}), do: "O"

  defp format_ir_answer({:con, "Answer", tag, [rows]}) when tag in ["sorted", "looped"] do
    lead = if tag == "sorted", do: "S:", else: "L:"

    toks =
      rows
      |> decode_ir_list()
      |> Enum.map(fn t ->
        t |> decode_ir_list() |> Enum.map(fn {:nat, b} -> b end) |> IO.iodata_to_binary()
      end)

    lead <> Enum.map_join(toks, "", &(&1 <> ","))
  end

  defp hex64(n) do
    n |> Integer.to_string(16) |> String.pad_leading(16, "0") |> String.downcase()
  end

  defp run_tsort_qemu!(dir, stem, cases, prefix) do
    data_decls =
      Enum.map_join(cases, "\n", fn {name, str} ->
        bytes = :binary.bin_to_list(str)

        byte_line =
          if bytes == [],
            do: "",
            else: "  .byte " <> Enum.map_join(bytes, ", ", &Integer.to_string/1) <> "\n"

        """
        .align 2
        case_#{name}:
        #{byte_line}case_#{name}_end:
        """
      end)

    calls =
      Enum.map_join(cases, "\n", fn {name, _str} ->
        """
          bl #{prefix}muro_reset
          ldr r0, =case_#{name}
          ldr r1, =case_#{name}_end
          bl run_case
        """
      end)

    run_custom_qemu!(
      dir,
      stem,
      """
        push {lr}
      #{calls}
        pop {pc}
      """,
      extra_rodata: data_decls,
      include_tsort_runner: true,
      prefix: prefix
    )
  end

  defp run_custom_qemu!(dir, stem, main_body, opts \\ []) do
    prefix = Keyword.get(opts, :prefix, "")
    extra_rodata = Keyword.get(opts, :extra_rodata, "")
    extra_bss = Keyword.get(opts, :extra_bss, "")
    include_tsort_runner = Keyword.get(opts, :include_tsort_runner, false)
    include_hex64 = Keyword.get(opts, :include_hex64, false)

    tsort_runner =
      if include_tsort_runner do
        """
        @ r0 = start ptr, r1 = end ptr
        .align 2
        .type run_case, %function
        .thumb_func
        run_case:
          push {r4, r5, r6, r7, lr}
          movs r4, r0
          movs r5, r1
          ldr r6, =local_nil
        .Lmk_list:
          cmp r5, r4
          beq .Lmk_done
          subs r5, #1
          ldrb r7, [r5]
          movs r0, #16
          bl #{prefix}muro_alloc
          movs r1, #1
          str r1, [r0, #0]
          str r7, [r0, #4]
          movs r1, #0
          str r1, [r0, #8]
          str r6, [r0, #12]
          movs r6, r0
          b .Lmk_list
        .Lmk_done:
          movs r0, r6
          bl #{prefix}tsort
          movs r4, r0
          ldr r5, [r4, #0]
          cmp r5, #0
          beq .Lsorted
          cmp r5, #1
          beq .Llooped
          movs r0, #79
          bl putc
          movs r0, #10
          bl putc
          b .Lcase_end
        .Lsorted:
          movs r0, #83
          bl putc
          b .Lprint_rows
        .Llooped:
          movs r0, #76
          bl putc
        .Lprint_rows:
          movs r0, #58
          bl putc
          ldr r5, [r4, #4]
        .Lrow_loop:
          ldr r0, [r5, #0]
          cmp r0, #0
          beq .Lrows_done
          ldr r6, [r5, #4]
        .Ltok_loop:
          ldr r0, [r6, #0]
          cmp r0, #0
          beq .Ltok_done
          ldr r0, [r6, #4]
          bl putc
          ldr r6, [r6, #12]
          b .Ltok_loop
        .Ltok_done:
          movs r0, #44
          bl putc
          ldr r5, [r5, #12]
          b .Lrow_loop
        .Lrows_done:
          movs r0, #10
          bl putc
        .Lcase_end:
          pop {r4, r5, r6, r7, pc}
          .ltorg
        """
      else
        ""
      end

    hex64_helper =
      if include_hex64 do
        """
        @ print r1:r0 as 16 lowercase hex digits
        .align 2
        .type print_hex64, %function
        .thumb_func
        print_hex64:
          push {r4, r5, lr}
          movs r4, r0
          movs r0, r1
          bl print_hex32
          movs r0, r4
          bl print_hex32
          pop {r4, r5, pc}

        .align 2
        .type print_hex32, %function
        .thumb_func
        print_hex32:
          push {r4, r5, r6, lr}
          movs r4, r0
          movs r5, #28
        .Lhx_loop:
          movs r0, r4
          lsrs r0, r5
          movs r6, #15
          ands r0, r6
          cmp r0, #10
          blo .Lhx_dig
          adds r0, #87
          b .Lhx_out
        .Lhx_dig:
          adds r0, #48
        .Lhx_out:
          bl putc
          cmp r5, #0
          beq .Lhx_done
          subs r5, #4
          b .Lhx_loop
        .Lhx_done:
          pop {r4, r5, r6, pc}
        """
      else
        ""
      end

    harness = """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb

    .section .vectors, "a"
    .align 2
    .word _stack_top
    .word Reset_Handler
    .word HardFault_Handler
    .word HardFault_Handler

    .text
    .align 2
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =_stack_top
      mov sp, r0
      ldr r0, =__bss_start
      ldr r1, =__bss_end
      movs r2, #0
    .Lzero:
      cmp r0, r1
      bhs .Lzero_done
      str r2, [r0]
      adds r0, #4
      b .Lzero
    .Lzero_done:
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .

    .align 2
    .type HardFault_Handler, %function
    .thumb_func
    HardFault_Handler:
      ldr r1, =trap_msg
      movs r0, #4
      bkpt #0xAB
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .

    .align 2
    .type putc, %function
    .thumb_func
    putc:
      ldr r1, =chbuf
      strb r0, [r1]
      movs r0, #3
      bkpt #0xAB
      bx lr

    @ print unsigned r0 in decimal followed by newline
    .align 2
    .type print_u32, %function
    .thumb_func
    print_u32:
      push {r4, r5, r6, lr}
      ldr r4, =numbuf
      adds r4, #12
      movs r5, #0
      cmp r0, #0
      bne .Lpu_loop
      movs r0, #48
      bl putc
      b .Lpu_nl
    .Lpu_loop:
      cmp r0, #0
      beq .Lpu_emit
      movs r1, #0
    .Lpu_div:
      cmp r0, #10
      blo .Lpu_rem
      subs r0, #10
      adds r1, #1
      b .Lpu_div
    .Lpu_rem:
      adds r0, #48
      subs r4, #1
      strb r0, [r4]
      adds r5, #1
      movs r0, r1
      b .Lpu_loop
    .Lpu_emit:
      cmp r5, #0
      beq .Lpu_nl
      ldrb r0, [r4]
      adds r4, #1
      subs r5, #1
      bl putc
      b .Lpu_emit
    .Lpu_nl:
      movs r0, #10
      bl putc
      pop {r4, r5, r6, pc}
      .ltorg

    #{tsort_runner}
    #{hex64_helper}

    .align 2
    .global main
    .type main, %function
    .thumb_func
    main:
    #{main_body}
      .ltorg

    .section .rodata
    .align 2
    local_nil:
      .word 0
    trap_msg:
      .asciz "TRAP\\n"
    #{extra_rodata}

    .section .bss
    .align 2
    chbuf:
      .space 4
    numbuf:
      .space 16
    #{extra_bss}
    """

    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), harness)
    assemble!(dir, "harness.s")
    link!(dir, stem)
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
  end

  defp book!(src) do
    dir = tmp_dir()
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    case Muro.Load.file(path, []) do
      {:ok, book} -> book
      {:error, msg} -> flunk(msg)
    end
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_tsort_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp assemble!(dir, src) do
    obj = Path.basename(src, ".s") <> ".o"

    {out, status} =
      System.cmd(tool!("arm-none-eabi-as"), ["-mcpu=cortex-m0", "-mthumb", "-o", obj, src],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    assert out == "", out
    obj
  end

  defp link!(dir, stem) do
    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "#{stem}.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  defp nm!(dir, args) do
    {out, status} =
      System.cmd(tool!("arm-none-eabi-nm"), args, cd: dir, stderr_to_stdout: true)

    assert status == 0, out
    out
  end

  defp qemu!(dir) do
    port =
      Port.open({:spawn_executable, tool!("qemu-system-arm")}, [
        :binary,
        :exit_status,
        :stderr_to_stdout,
        {:cd, dir},
        {:args,
         [
           "-M",
           "microbit",
           "-nographic",
           "-monitor",
           "none",
           "-semihosting-config",
           "enable=on,target=native",
           "-kernel",
           "prog.elf"
         ]}
      ])

    collect(port, "")
  end

  defp collect(port, acc) do
    receive do
      {^port, {:data, data}} -> collect(port, acc <> data)
      {^port, {:exit_status, status}} -> {acc, status}
    after
      20_000 ->
        case Port.info(port, :os_pid) do
          {:os_pid, pid} -> System.cmd("kill", ["-9", Integer.to_string(pid)])
          _ -> :ok
        end

        Port.close(port)
        flunk("qemu hung\n#{acc}")
    end
  end

  defp tool!(name) do
    path = System.find_executable(name)
    assert is_binary(path) and File.regular?(path), "#{name} not found"
    path
  end
end
