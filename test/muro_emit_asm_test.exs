defmodule Muro.EmitAsmTest do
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

  test "half and plus match the Nat NIF" do
    dir = tmp_dir()
    File.cp!("examples/half_ok.muro", Path.join(dir, "half_asm.muro"))
    source = File.read!(emit_asm!(dir, "half_asm"))
    assert source =~ ".global half"
    assert source =~ ".global plus"
    refute source =~ "IsEven"
    refute source =~ "half_ok"

    capture_io(fn ->
      Mix.Tasks.Muro.Emit.run([Path.join(dir, "half_asm.muro"), "--backend", "c"])
    end)

    on_exit(fn ->
      :code.delete(:"Elixir.HalfAsm")
      :code.purge(:"Elixir.HalfAsm")
    end)

    Code.compile_file(Path.join(dir, "half_asm.ex"))
    half = fn n -> apply(:"Elixir.HalfAsm", :half, [n]) end
    plus = fn n, m -> apply(:"Elixir.HalfAsm", :plus, [n, m]) end

    out =
      run_asm!(dir, "half_asm", """
        push {r4, r5, r6, lr}
        movs r0, #4
        bl muro_from_u64
        bl half
        bl muro_to_u64
        movs r4, r0
        movs r0, #2
        bl muro_from_u64
        movs r5, r0
        movs r0, #3
        bl muro_from_u64
        movs r1, r0
        movs r0, r5
        bl plus
        bl muro_to_u64
        movs r1, r0
        movs r0, r4
        bl print_pair
        pop {r4, r5, r6, pc}
      """)

    assert half.(4) == 2
    assert plus.(2, 3) == 5
    assert out == "#{half.(4)} #{plus.(2, 3)}\n"
  end

  test "run internal is a label and inc(4) is 5" do
    dir = tmp_dir()
    File.cp!("examples/internal_ok.muro", Path.join(dir, "internal_ok.muro"))
    source = File.read!(emit_asm!(dir, "internal_ok"))
    assert source =~ ".global inc"
    refute source =~ ".global step"

    out =
      run_asm!(dir, "internal_ok", """
        push {r4, lr}
        movs r0, #4
        bl muro_from_u64
        bl inc
        bl muro_to_u64
        bl print_one
        pop {r4, pc}
      """)

    assert out == "5\n"
  end

  test "an applied lambda runs" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "apply_lam.muro"), """
    def id : run Π (n : Nat) → Nat :=
      λ (n : Nat) → (λ (m : Nat) → suc m) n

    def keep : run Π (n : Nat) → Nat :=
      λ (n : Nat) → (λ (- k : Nat) → n) 0
    """)

    emit_asm!(dir, "apply_lam")

    out =
      run_asm!(dir, "apply_lam", """
        push {r4, lr}
        movs r0, #3
        bl muro_from_u64
        bl id
        bl muro_to_u64
        movs r4, r0
        movs r0, #5
        bl muro_from_u64
        bl keep
        bl muro_to_u64
        movs r1, r0
        movs r0, r4
        bl print_pair
        pop {r4, pc}
      """)

    assert out == "4 5\n"
  end

  test "a stream and an Atom book are refused, a list emits, and a five-argument Nat is a checked word" do
    dir = tmp_dir()

    File.cp!("examples/nats.muro", Path.join(dir, "nats.muro"))
    refute_scope(dir, "nats")

    File.cp!("examples/list.muro", Path.join(dir, "list.muro"))
    list_src = lower!(dir, "list", :alloc)
    assert list_src =~ ".global muro_alloc\n"
    assemble!(dir, "list.s")

    File.cp!("examples/sort.muro", Path.join(dir, "sort.muro"))
    refute_scope(dir, "sort")

    # Five parameters leave the Nat fragment (at most four). The protocol
    # image still emits the run. The last argument sits on the stack.
    wide = Path.join(dir, "wide.muro")

    File.write!(wide, """
    def wide : run Π (a : Nat) → Π (b : Nat) → Π (c : Nat) → Π (d : Nat) → Π (e : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → λ (c : Nat) → λ (d : Nat) → λ (e : Nat) → e
    """)

    source = lower!(dir, "wide", :alloc)
    assert source =~ ".global wide\n"
    refute source =~ "arena"
    refute source =~ "muro_suc:"
    {funs, reps} = image!(wide)
    nat = &{:nat, &1}

    assert agree_proto!(dir, "wide", funs, reps, [
             {"wide", [nat.(1), nat.(2), nat.(3), nat.(4), nat.(9)]}
           ])
  end

  test "a tensor and a bare lambda are refused before a file is written" do
    dir = tmp_dir()
    nx = Path.join(dir, "nx_add.muro")
    File.cp!("examples/nx_add.muro", nx)

    assert_raise Mix.Error, ~r/c:machine/, fn ->
      Mix.Tasks.Muro.Emit.run([nx, "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "nx_add.s"))

    lam = Path.join(dir, "lam.muro")

    File.write!(lam, """
    def bad : run Π (f : Π (x : Nat) → Nat) → Nat :=
      λ (f : Π (x : Nat) → Nat) → f 0
    """)

    assert_raise Mix.Error, ~r/c:lambda/, fn ->
      Mix.Tasks.Muro.Emit.run([lam, "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "lam.s"))
  end

  defp refute_scope(dir, name) do
    path = Path.join(dir, "#{name}.muro")

    assert_raise Mix.Error, ~r/asm:scope/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "#{name}.s"))
  end

  test "a closed numeral is the successor chain" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "two.muro"), "def two : run Nat := 2\n")
    source = File.read!(emit_asm!(dir, "two"))
    assert source =~ "  ldr r0, =muro_zero_obj\n  bl muro_suc\n  bl muro_suc"
  end

  # -- the zero-heap protocol image --------------------------------------

  # Vendored verbatim from murolang/muro-http at
  # b0acb6282866c5db0f0061451e68981547a8fbf8 (priv/muro/ws/).
  @ws "test/fixtures/muro-http/ws"

  # Shift counts are closed numerals, so each count is its own run. 0 and
  # 64 are the identity and the empty word; 100 is past the width.
  @shifts [0, 1, 31, 32, 33, 63, 64, 100]
  @edge64 [0, 1, 1 <<< 31, 1 <<< 32, (1 <<< 32) + 1, 1 <<< 63, (1 <<< 63) - 1, (1 <<< 64) - 1]

  # Nat runs of the WebSocket books. They are checked words on the
  # protocol image, beside the byte runs.
  @nat_wrappers ~w(headKindAt headLen headSize codeOk)

  test "utf8Step, byteClass, and owed run every state and octet on QEMU" do
    dir = tmp_dir()
    File.cp!(Path.join(@ws, "utf8.muro"), Path.join(dir, "utf8.muro"))
    source = File.read!(emit_asm!(dir, "utf8"))
    assert_zero_heap(dir, "utf8", source)
    {funs, reps} = image!(Path.join(dir, "utf8.muro"))

    main = """
      push {r4, r5, r6, lr}
      movs r5, #0
    1:
      movs r0, r5
      bl byteClass
      bl put_tag
      adds r5, #1
      cmp r5, #255
      bls 1b
      bl put_nl
      movs r4, #0
    2:
      movs r5, #0
    3:
      movs r0, r4
      movs r1, r5
      bl utf8Step
      bl put_tag
      adds r5, #1
      cmp r5, #255
      bls 3b
      bl put_nl
      movs r0, r4
      bl owed
      bl put_hex64
      bl put_nl
      adds r4, #1
      cmp r4, #8
      bls 2b
      pop {r4, r5, r6, pc}
    """

    out = run_proto!(dir, "utf8", main, "")
    states = ctors(reps, "Utf8")

    class_line =
      for b <- 0..255, into: "" do
        tag(reps, ok!(Muro.IR.Eval.call(funs, "byteClass", [{:word, :u8, b}])))
      end

    state_lines =
      for s <- states do
        step =
          for b <- 0..255, into: "" do
            tag(reps, ok!(Muro.IR.Eval.call(funs, "utf8Step", [con(s), {:word, :u8, b}])))
          end

        {:word, :u64, owed} = ok!(Muro.IR.Eval.call(funs, "owed", [con(s)]))
        [step, hex64(owed)]
      end

    assert out == Enum.join([class_line | List.flatten(state_lines)], "\n") <> "\n"
  end

  test "utf8Feed, utf8Check, and utf8Split match the IR on every vector of the book" do
    dir = tmp_dir()
    File.cp!(Path.join(@ws, "utf8.muro"), Path.join(dir, "utf8.muro"))
    source = File.read!(emit_asm!(dir, "utf8"))
    assert_zero_heap(dir, "utf8", source)
    {funs, reps} = image!(Path.join(dir, "utf8.muro"))
    book = File.read!(Path.join(dir, "utf8.muro"))

    vectors =
      Enum.uniq(
        evidence_bytes(book) ++
          [
            "",
            "plain ASCII",
            "\xce\xba\xe1\xbd\xb9\xcf\x83\xce\xbc\xce\xb5",
            "\xe2\x82\xac",
            "\xf0\x9f\x98\x80",
            "\xc0\xaf",
            "\xed\xa0\x80",
            "\xf4\x90\x80\x80",
            "\xf5",
            "\xff",
            "\xe2\x82"
          ]
      )

    pairs =
      for line <- String.split(book, "\n"),
          line =~ "utf8Split b\"",
          [a, b] =
            Regex.scan(~r/b"((?:[^"\\]|\\.)*)"/, line) |> Enum.map(&unescape(Enum.at(&1, 1))),
          do: {a, b}

    states = ctors(reps, "Utf8")

    cases =
      Enum.map(vectors, &{"utf8Check", [{:bytes, &1}]}) ++
        Enum.map(vectors, &{"utf8Check", [{:ram, &1}]}) ++
        Enum.map(pairs, fn {a, b} -> {"utf8Split", [{:bytes, a}, {:bytes, b}]} end) ++
        for s <- states, v <- ["", "\x80", "\xa0\x80", "a", "\x90\x80\x80"] do
          {"utf8Feed", [con(s), {:bytes, v}]}
        end

    assert length(pairs) >= 6
    assert_cases(dir, "utf8", funs, reps, cases)
  end

  test "parseHead, kindOf, and headOpOf match the IR on the WebSocket frame vectors" do
    dir = tmp_dir()
    book = File.read!(Path.join(@ws, "frame.muro"))
    File.write!(Path.join(dir, "ws_frame.muro"), book)
    source = File.read!(emit_asm!(dir, "ws_frame"))
    assert_zero_heap(dir, "ws_frame", source)
    assert source =~ ".global parseHead"
    {funs, reps} = image!(Path.join(dir, "ws_frame.muro"))

    vectors =
      Enum.uniq(
        evidence_bytes(book) ++
          [
            # 64-bit length past 2^32: the high word must survive be64.
            "\x82\xff\x00\x00\x00\x01\x00\x00\x00\x05",
            "\x82\xff\x00\x00\x00\x01\x00\x00\x00\x05\x01\x02\x03",
            "\x82\xff\x00\x00\x00\x01\x00\x00\x00\x05\x01\x02\x03\x04",
            "\x81\xfe\x00\x7e\x0a\x0b\x0c\x0d",
            "\x88\x02\x03\xe8",
            "\x88\x7e\x00\x7e",
            "\x09\x00",
            "\xf1\x00",
            "\x82"
          ]
      )

    roles = for r <- ctors(reps, "Role"), do: con(r)
    limits = [256, 16_777_216, 1 <<< 40, (1 <<< 64) - 1]

    heads =
      for v <- vectors, role <- roles, lim <- limits do
        {v, role, lim,
         ok!(Muro.IR.Eval.call(funs, "parseHead", [{:bytes, v}, role, {:word, :u64, lim}]))}
      end

    cases =
      Enum.map(heads, fn {v, role, lim, _} ->
        {"parseHead", [{:bytes, v}, role, {:word, :u64, lim}]}
      end) ++
        (heads
         |> Enum.map(&elem(&1, 3))
         |> Enum.uniq()
         |> Enum.flat_map(fn h ->
           [{"kindOf", [h]}, {"headOpOf", [h]}, {"headLenOf", [h]}, {"headSizeOf", [h]}]
         end)) ++
        for v <- vectors, role <- roles do
          {"headKind", [{:bytes, v}, role]}
        end

    big =
      Enum.any?(heads, fn {_, _, _, {:con, "Head", "frame", fields}} ->
        match?({:word, :u64, n} when n > 4_294_967_295, Enum.at(fields, 4))
      end)

    assert big, "no 64-bit length above 2^32 in the vectors"
    assert_cases(dir, "ws_frame", funs, reps, cases)
  end

  test "the frame book's enums, close codes, and fragment machine match the IR" do
    dir = tmp_dir()

    File.cp!(Path.join(@ws, "frame.muro"), Path.join(dir, "ws_frame.muro"))

    emit_asm!(dir, "ws_frame")
    {funs, reps} = image!(Path.join(dir, "ws_frame.muro"))
    ops = for o <- ctors(reps, "Op"), do: con(o)
    frags = for f <- ctors(reps, "Frag"), do: con(f)

    cases =
      for(s <- frags, o <- ops, fin <- [true, false], do: {"fragNext", [s, o, fin]}) ++
        for(w <- 0..16, do: {"opOf", [{:word, :u64, w}]}) ++
        for(
          c <- [
            0,
            999,
            1000,
            1003,
            1004,
            1007,
            1011,
            1012,
            2999,
            3000,
            4999,
            5000,
            (1 <<< 32) + 1000
          ],
          do: {"validCode", [{:word, :u64, c}]}
        ) ++
        for p <- ["", "\x03", "\x03\xe8", "\x03\xe8bye", "\x03\xed", "\x13\x87", "\x13\x88"],
            ok <- [true, false] do
          {"closeOf", [{:bytes, p}, ok]}
        end

    assert_cases(dir, "ws_frame", funs, reps, cases)
  end

  test "words, views, folds, stack arguments, and a frame past 1020 bytes match the IR" do
    dir = tmp_dir()

    File.write!(
      Path.join(dir, "words.muro"),
      File.read!("test/fixtures/asm_words.muro") <> big_book(64) <> shift_book(@shifts)
    )

    source = File.read!(emit_asm!(dir, "words"))
    assert_zero_heap(dir, "words", source)
    assert source =~ "muro_umul64"
    # The 64-word struct is read from its incoming slots, so the frame
    # that crosses 1020 uses the one-instruction window.
    assert source =~ "add r7, sp, #1020" or source =~ "add r7, sp, r7"
    {funs, reps} = image!(Path.join(dir, "words.muro"))
    u64 = &{:word, :u64, &1}
    u8 = &{:word, :u8, &1}
    u32 = &{:word, :u32, &1}
    m = (1 <<< 64) - 1
    text = "Host: a:b\nX: y\n\nbody"

    cases =
      [
        {"mix",
         [
           u8.(200),
           u64.(0xDEADBEEF_12345678),
           u8.(100),
           u64.(0x0123_4567_89AB_CDEF),
           {:bytes, "abcdef"},
           u8.(255)
         ]},
        {"mix", [u8.(0), u64.(m), u8.(1), u64.(m), {:bytes, ""}, u8.(1)]},
        {"sh64", [u64.(0x8000_0001_F00D_0003)]},
        {"sh64", [u64.(m)]},
        {"bsum", [{:bytes, ""}]},
        {"bcount", [{:bytes, ""}, u8.(10)]},
        {"scanSum", [{:bytes, text}]},
        {"scanSum", [{:bytes, ""}]},
        {"bsum", [{:bytes, text}]},
        {"bcount", [{:bytes, text}, u8.(10)]},
        {"getAt", [{:bytes, "xyz"}, u64.(2)]},
        {"getAt", [{:bytes, "xyz"}, u64.(3)]},
        {"getAt", [{:bytes, "xyz"}, u64.(1 <<< 32)]},
        {"lit", [{:bytes, "GET "}]},
        {"lit", [{:bytes, "GET"}]},
        {"lit", [{:bytes, "PUT "}]},
        {"roundBig", [u64.(5)]},
        {"roundBig", [u64.(m - 3)]},
        {"pickBig", [u64.(9), u64.(1 <<< 40)]}
      ] ++
        for(x <- [0, 1, 7, 128, 255], y <- [0, 3, 200, 255], do: {"ops8", [u8.(x), u8.(y)]}) ++
        for(
          x <- [0, 1, 0xFFFF_FFFF, 0x8000_0000],
          y <- [0, 7, 0xFFFF_FFFF],
          do: {"ops32", [u32.(x), u32.(y)]}
        ) ++
        for(
          x <- @edge64,
          y <- @edge64,
          do: {"lt64", [u64.(x), u64.(y)]}
        ) ++
        for(
          n <- @shifts,
          x <- @edge64 ++ [0x8000_0001_F00D_0003, 0x0123_4567_89AB_CDEF],
          op <- ["shl", "shr"],
          do: {"#{op}#{n}", [u64.(x)]}
        ) ++
        for s <- ["ab:cd", "abc", "", "xab:"],
            o <- [0, 1, 4, 5, 1 <<< 32],
            n <- [0, 2, 3, 1 <<< 33] do
          {"views", [{:bytes, s}, u64.(o), u64.(n)]}
        end

    assert_cases(dir, "words", funs, reps, cases)
  end

  # A 260-word unboxed value makes a local frame past 1020. `muli` and
  # `divi` lower as `{:call, "muro_umul64", ...}` and `{:call,
  # "muro_udiv64", ...}`. Sixteen live U32s fill r0-r6, r12, and
  # r8-r11, so a far load of a high register goes through r6.
  test "a generated far frame keeps the r7 window across a helper call and stages high registers in r6" do
    dir = tmp_dir()
    n = 260
    names = Enum.map_join(0..(n - 1), " ", &"f#{&1}")
    fields = Enum.map_join(0..(n - 1), " → ", &"Π (+ f#{&1} : U32)")
    zeros = Enum.map_join(0..(n - 1), " ", fn _ -> "(toU32 0)" end)
    press_params = Enum.map_join(0..15, " → ", &"Π (+ a#{&1} : U32)")
    press_binders = Enum.map_join(0..15, " → ", &"λ (+ a#{&1} : U32)")

    press_sum =
      Enum.reduce(15..0//-1, "f259", fn i, acc ->
        "addi a#{i} (#{acc})"
      end)

    File.write!(Path.join(dir, "farcall.muro"), """
    unboxed data Far : Type where
      far : #{fields} → Far

    def mkFar : run Far :=
      far #{zeros}

    def farMul : run Π (+ a : U64) → Π (+ b : U64) → U64 :=
      λ (+ a : U64) → λ (+ b : U64) →
        match mkFar motive (λ _ → U64)
          | far #{names} => addi (muli (addi a (asU64 f258)) b) (asU64 f259)

    def farDiv : run Π (+ a : U64) → Π (+ b : U64) → U64 :=
      λ (+ a : U64) → λ (+ b : U64) →
        match mkFar motive (λ _ → U64)
          | far #{names} =>
            match (divi (addi a (asU64 f258)) b) motive (λ _ → U64)
              | wsome q => addi q (asU64 f259)
              | wnone => asU64 f259

    def farPress : run #{press_params} → U32 :=
      #{press_binders} →
        match mkFar motive (λ _ → U32)
          | far #{names} => #{press_sum}
    """)

    source = lower!(dir, "farcall", :alloc)
    mul = function_text(source, "farMul")
    div = function_text(source, "farDiv")
    press = function_text(source, "farPress")

    assert mul =~ "bl muro_umul64"
    assert div =~ "bl muro_udiv64"

    after_mul = mul |> String.split("bl muro_umul64", parts: 2) |> Enum.at(1)
    assert after_mul, "farMul has no bl muro_umul64"
    refute after_mul =~ ~r/add r7, sp/
    assert after_mul =~ ~r/ldr r\d+, \[r7, #/

    # farDiv matches on Opt, so a label after the call rematerializes
    # the window. The call itself is still a generated `{:call,
    # "muro_udiv64", ...}` in a far frame; agreement is checked below.
    assert div =~ ~r/add r7, sp/

    assert press =~ ~r/mov r(8|9|10|11|12), r6/
    refute press =~ "movs r7, r6"

    {funs, reps} = image!(Path.join(dir, "farcall.muro"))
    u64 = &{:word, :u64, &1}
    u32 = &{:word, :u32, &1}

    cases =
      [
        {"farMul", [u64.(3), u64.(5)]},
        {"farMul", [u64.(0x1_0000_0001), u64.(0x1_0000_0002)]},
        {"farDiv", [u64.(100), u64.(4)]},
        {"farDiv", [u64.(7), u64.(0)]},
        {"farDiv", [u64.(0), u64.(1)]},
        {"farPress", Enum.map(0..15, &u32.(&1 + 1))}
      ]

    agree_proto!(dir, "farcall", funs, reps, cases)
  end

  test "an allocating slice op and multi-constructor unboxed data stay asm:scope while boxed data lowers" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "cat.muro"), """
    def bcat_len : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
      λ (+ a : Bytes) → λ (+ b : Bytes) → bytesLen (bytesCat a b)
    """)

    refute_scope(dir, "cat")

    File.write!(Path.join(dir, "mixed.muro"), """
    def wide : run Π (+ n : Nat) → U64 := λ (+ n : Nat) → toU64 n
    def has : run Π (n : U8) → U8 := λ (n : U8) → addi n (toU8 1)
    """)

    source = lower!(dir, "mixed", :alloc)
    assert source =~ ".global wide\n"
    refute source =~ "arena"
    refute source =~ "muro_suc"

    File.write!(Path.join(dir, "unboxed_choice.muro"), """
    unboxed data Choice : Type where
      no : Choice
      yes : Π (+ n : U64) → Choice

    def takeC : run Π (+ c : Choice) → U64 :=
      λ (+ c : Choice) → match c motive (λ _ → U64) | no => toU64 0 | yes n => n
    """)

    refute_scope(dir, "unboxed_choice")

    File.write!(Path.join(dir, "rec.muro"), """
    data Rec : Type where
      rec : Π (+ n : U64) → Π (+ r : Rec) → Rec

    def recN : run Π (+ r : Rec) → U64 :=
      λ (+ r : Rec) → match r motive (λ _ → U64) | rec n _ => n
    """)

    lower!(dir, "rec", :alloc)
    assemble!(dir, "rec.s")

    File.write!(Path.join(dir, "mutual.muro"), """
    data BoxA : Type where
      aa : Π (+ b : BoxB) → BoxA

    data BoxB : Type where
      bb : Π (+ a : BoxA) → BoxB

    def fromA : run Π (+ a : BoxA) → U8 :=
      λ (+ a : BoxA) → match a motive (λ _ → U8) | aa _ => toU8 1
    """)

    lower!(dir, "mutual", :alloc)
    assemble!(dir, "mutual.s")

    File.write!(Path.join(dir, "choice.muro"), """
    data Choice : Type where
      no : Choice
      yes : Π (+ n : U64) → Choice

    def takeC : run Π (+ c : Choice) → U64 :=
      λ (+ c : Choice) → match c motive (λ _ → U64) | no => toU64 0 | yes n => n
    """)

    lower!(dir, "choice", :alloc)
    assemble!(dir, "choice.s")
  end

  test "a string and may fail are refused with their own reasons before a file is written" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "str.muro"), ~s(def greeting : run String := "hi"\n))

    assert_raise Mix.Error, ~r/c:string/, fn ->
      Mix.Tasks.Muro.Emit.run([Path.join(dir, "str.muro"), "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "str.s"))
    File.cp!("examples/may-fail-free.muro", Path.join(dir, "may-fail-free.muro"))

    assert_raise Mix.Error, ~r/c:mayfail/, fn ->
      Mix.Tasks.Muro.Emit.run([Path.join(dir, "may-fail-free.muro"), "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "may-fail-free.s"))
  end

  @composites """
  unboxed data Color : Type where
    red : Color
    green : Color
    blue : Color

  unboxed data One : Type where
    one : Π (+ v : U8) → One

  unboxed data OneC : Type where
    onec : Π (+ c : Color) → OneC

  unboxed data Two : Type where
    two : Π (+ a : U8) → Π (+ b : U8) → Two

  unboxed data Mixed : Type where
    mixed : Π (+ a : U8) → Π (+ b : U64) → Π (+ c : U8) → Mixed

  def mkOne : run Π (+ x : U8) → One :=
    λ (+ x : U8) → one (addi x (toU8 1))

  def unOne : run Π (+ o : One) → U8 :=
    λ (+ o : One) → match o motive (λ _ → U8) | one v => addi v (toU8 2)

  def mkOneC : run Π (+ x : U8) → OneC :=
    λ (+ x : U8) →
      match (lti x (toU8 100)) motive (λ _ → OneC)
        | wtrue => onec red
        | wfalse => onec blue

  def unOneC : run Π (+ o : OneC) → U8 :=
    λ (+ o : OneC) →
      match o motive (λ _ → U8)
        | onec c => (match c motive (λ _ → U8) | red => toU8 10 | green => toU8 20 | blue => toU8 30)

  def mkTwo : run Π (+ x : U8) → Π (+ y : U8) → Two :=
    λ (+ x : U8) → λ (+ y : U8) → two x y

  def twoSwap : run Π (+ t : Two) → Two :=
    λ (+ t : Two) → match t motive (λ _ → Two) | two a b => two b (addi a (toU8 1))

  def mkMixed : run Π (+ x : U8) → Π (+ y : U64) → Mixed :=
    λ (+ x : U8) → λ (+ y : U64) → mixed x (muli y (toU64 3)) (addi x (toU8 1))

  def mixedSum : run Π (+ m : Mixed) → U64 :=
    λ (+ m : Mixed) → match m motive (λ _ → U64) | mixed a b c => addi b (asU64 (addi a c))

  def mixedRound : run Π (+ x : U8) → Π (+ y : U64) → U64 :=
    λ (+ x : U8) → λ (+ y : U64) → mixedSum (mkMixed x y)

  def mixedBack : run Π (+ m : Mixed) → Mixed :=
    λ (+ m : Mixed) → match m motive (λ _ → Mixed) | mixed a b c => mixed c (addi b (toU64 1)) a

  def optAt : run Π (+ s : Slice) → Π (+ i : U64) → Opt U8 :=
    λ (+ s : Slice) → λ (+ i : U64) → sliceGet s i

  def optOr : run Π (+ o : Opt U8) → Π (+ d : U8) → U8 :=
    λ (+ o : Opt U8) → λ (+ d : U8) → match o motive (λ _ → U8) | wsome v => v | wnone => d

  def optMk : run Π (+ x : U8) → Opt U8 :=
    λ (+ x : U8) →
      match (lti x (toU8 128)) motive (λ _ → Opt U8)
        | wtrue => wsome x
        | wfalse => wnone

  def dropN : run Π (+ s : Slice) → Π (+ n : U64) → Slice :=
    λ (+ s : Slice) → λ (+ n : U64) → slice s n (subi (sliceLen s) n)

  def untilColon : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceUntil s (toU8 58)

  def afterColon : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceAfter s (toU8 58)
  """

  test "small composites are one register, and padded, mixed, Opt, and slice results match the IR" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "comp.muro"), @composites)
    source = File.read!(emit_asm!(dir, "comp"))
    assert_zero_heap(dir, "comp", source)
    refute source =~ "muro_udiv64"
    refute source =~ "muro_urem64"
    {funs, reps} = image!(Path.join(dir, "comp.muro"))
    u8 = &{:word, :u8, &1}
    u64 = &{:word, :u64, &1}
    cc = fn d, c, fs -> {:con, d, c, fs} end
    m = (1 <<< 64) - 1

    cases =
      for(x <- [0, 5, 99, 100, 254, 255], do: {"mkOne", [u8.(x)]}) ++
        for(x <- [0, 5, 255], do: {"unOne", [cc.("One", "one", [u8.(x)])]}) ++
        for(x <- [0, 99, 100, 255], do: {"mkOneC", [u8.(x)]}) ++
        for(
          c <- ["red", "green", "blue"],
          do: {"unOneC", [cc.("OneC", "onec", [con({"Color", c})])]}
        ) ++
        for(x <- [0, 255], y <- [0, 7, 255], do: {"mkTwo", [u8.(x), u8.(y)]}) ++
        [
          {"twoSwap", [cc.("Two", "two", [u8.(1), u8.(255)])]},
          {"mkMixed", [u8.(200), u64.(0x1234_5678_9ABC_DEF0)]},
          {"mkMixed", [u8.(0), u64.(m)]},
          {"mixedSum", [cc.("Mixed", "mixed", [u8.(9), u64.(1 <<< 40), u8.(250)])]},
          {"mixedRound", [u8.(255), u64.(m - 5)]},
          {"mixedBack", [cc.("Mixed", "mixed", [u8.(1), u64.(m), u8.(2)])]}
        ] ++
        for(i <- [0, 2, 3, 1 <<< 32], do: {"optAt", [{:bytes, "xyz"}, u64.(i)]}) ++
        [{"optAt", [{:bytes, ""}, u64.(0)]}] ++
        for(
          o <- [:none, {:some, u8.(0)}, {:some, u8.(255)}],
          d <- [0, 77],
          do: {"optOr", [o, u8.(d)]}
        ) ++
        for(x <- [0, 127, 128, 255], do: {"optMk", [u8.(x)]}) ++
        for(s <- ["abc", ""], n <- [0, 1, 3, 4], do: {"dropN", [{:bytes, s}, u64.(n)]}) ++
        for(
          s <- ["ab:cd", ":", "abc", "", "a:"],
          f <- ["untilColon", "afterColon"],
          do: {f, [{:bytes, s}]}
        )

    assert_cases(dir, "comp", funs, reps, cases)
  end

  test "unsigned division, Opt U64, and flat boxed data agree with the IR" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "div.muro"), """
    data Tag : Type where
      tag : Π (+ b : U8) → Tag

    data Pair : Type where
      pair : Π (+ a : U8) → Π (+ b : U32) → Pair

    data Wide : Type where
      wide : Π (+ a : U8) → Π (+ n : U64) → Π (+ c : U8) → Wide

    data Nest : Type where
      nest : Π (+ p : Pair) → Π (+ n : U64) → Nest

    def div64 : run Π (+ n : U64) → Π (+ d : U64) → Opt U64 :=
      λ (+ n : U64) → λ (+ d : U64) → divi n d

    def rem64 : run Π (+ n : U64) → Π (+ d : U64) → Opt U64 :=
      λ (+ n : U64) → λ (+ d : U64) → remi n d

    def qOr0 : run Π (+ n : U64) → Π (+ d : U64) → U64 :=
      λ (+ n : U64) → λ (+ d : U64) →
        match (divi n d) motive (λ _ → U64) | wsome q => q | wnone => toU64 0

    def div32 : run Π (+ n : U32) → Π (+ d : U32) → Opt U32 :=
      λ (+ n : U32) → λ (+ d : U32) → divi n d

    def rem32 : run Π (+ n : U32) → Π (+ d : U32) → Opt U32 :=
      λ (+ n : U32) → λ (+ d : U32) → remi n d

    def div8 : run Π (+ n : U8) → Π (+ d : U8) → Opt U8 :=
      λ (+ n : U8) → λ (+ d : U8) → divi n d

    def rem8 : run Π (+ n : U8) → Π (+ d : U8) → Opt U8 :=
      λ (+ n : U8) → λ (+ d : U8) → remi n d

    def none64 : run Opt U64 := wnone

    def some64 : run Π (+ n : U64) → Opt U64 :=
      λ (+ n : U64) → wsome n

    def take64 : run Π (+ o : Opt U64) → U64 :=
      λ (+ o : Opt U64) → match o motive (λ _ → U64) | wsome n => n | wnone => toU64 0

    def idOpt : run Π (+ o : Opt U64) → Opt U64 :=
      λ (+ o : Opt U64) → o

    def passedNone : run Opt U64 := idOpt wnone

    def passedSome : run Π (+ n : U64) → Opt U64 :=
      λ (+ n : U64) → idOpt (wsome n)

    def split : run Π (+ a : U8) → Π (+ o : Opt U64) → U64 :=
      λ (+ a : U8) → λ (+ o : Opt U64) →
        match o motive (λ _ → U64) | wsome n => addi n (asU64 a) | wnone => asU64 a

    def mkTag : run Π (+ b : U8) → Tag :=
      λ (+ b : U8) → tag (addi b (toU8 1))

    def unTag : run Π (+ t : Tag) → U8 :=
      λ (+ t : Tag) → match t motive (λ _ → U8) | tag b => b

    def mkPair : run Π (+ a : U8) → Π (+ b : U32) → Pair :=
      λ (+ a : U8) → λ (+ b : U32) → pair a b

    def pairSum : run Π (+ p : Pair) → U32 :=
      λ (+ p : Pair) → match p motive (λ _ → U32) | pair a b => addi (asU32 a) b

    def mkWide : run Π (+ a : U8) → Π (+ n : U64) → Π (+ c : U8) → Wide :=
      λ (+ a : U8) → λ (+ n : U64) → λ (+ c : U8) → wide a n c

    def wideSum : run Π (+ w : Wide) → U64 :=
      λ (+ w : Wide) →
        match w motive (λ _ → U64) | wide a n c => addi n (addi (asU64 a) (asU64 c))

    def mkNest : run Π (+ a : U8) → Π (+ b : U32) → Π (+ n : U64) → Nest :=
      λ (+ a : U8) → λ (+ b : U32) → λ (+ n : U64) → nest (pair a b) n

    def nestN : run Π (+ x : Nest) → U64 :=
      λ (+ x : Nest) → match x motive (λ _ → U64) | nest _ n => n
    """)

    only = Path.join(dir, "divonly.muro")

    File.write!(only, """
    def q : run Π (+ n : U64) → Π (+ d : U64) → Opt U64 :=
      λ (+ n : U64) → λ (+ d : U64) → divi n d
    """)

    only_s = File.read!(emit_asm!(dir, "divonly"))
    assert only_s =~ "muro_udiv64"
    refute only_s =~ "muro_urem64"
    assert_zero_heap(dir, "divonly", only_s)

    File.write!(Path.join(dir, "remonly.muro"), """
    def r : run Π (+ n : U64) → Π (+ d : U64) → Opt U64 :=
      λ (+ n : U64) → λ (+ d : U64) → remi n d
    """)

    rem_s = File.read!(emit_asm!(dir, "remonly"))
    assert rem_s =~ "muro_urem64"
    refute rem_s =~ "muro_udiv64"

    {funs, reps} = image!(Path.join(dir, "div.muro"))
    u8 = &{:word, :u8, &1}
    u32 = &{:word, :u32, &1}
    u64 = &{:word, :u64, &1}
    m = (1 <<< 64) - 1
    ns = [0, 1, 7, 255, 1 <<< 31, 1 <<< 32, (1 <<< 32) + 3, 1 <<< 63, m]
    ds = [0, 1, 2, 3, 8, 100, 1 <<< 32, 1 <<< 63, m]
    n32 = [0, 1, 255, 256, 1 <<< 16, 0xFFFF_FFFF]
    d32 = [0, 1, 2, 7, 256, 0xFFFF_FFFF]
    n8 = [0, 1, 7, 16, 100, 255]
    d8 = [0, 1, 3, 8, 255]

    cases =
      for(n <- ns, d <- ds, do: {"div64", [u64.(n), u64.(d)]}) ++
        for(n <- ns, d <- ds, do: {"rem64", [u64.(n), u64.(d)]}) ++
        for(n <- [0, 1, 1 <<< 32, m], d <- [0, 1, 8, 1 <<< 63], do: {"qOr0", [u64.(n), u64.(d)]}) ++
        for(n <- n32, d <- d32, do: {"div32", [u32.(n), u32.(d)]}) ++
        for(n <- n32, d <- d32, do: {"rem32", [u32.(n), u32.(d)]}) ++
        for(n <- n8, d <- d8, do: {"div8", [u8.(n), u8.(d)]}) ++
        for(n <- n8, d <- d8, do: {"rem8", [u8.(n), u8.(d)]}) ++
        [
          {"none64", []},
          {"passedNone", []},
          {"some64", [u64.(0)]},
          {"some64", [u64.(m)]},
          {"some64", [u64.(1 <<< 40)]},
          {"passedSome", [u64.(7)]},
          {"passedSome", [u64.(m)]},
          {"take64", [:none]},
          {"take64", [{:some, u64.(0)}]},
          {"take64", [{:some, u64.(m)}]},
          {"take64", [{:some, u64.(1 <<< 63)}]},
          {"split", [u8.(3), :none]},
          {"split", [u8.(9), {:some, u64.(100)}]},
          {"split", [u8.(255), {:some, u64.(m - 10)}]},
          {"mkTag", [u8.(0)]},
          {"mkTag", [u8.(254)]},
          {"unTag", [{:con, "Tag", "tag", [u8.(7)]}]},
          {"mkPair", [u8.(1), u32.(2)]},
          {"mkPair", [u8.(255), u32.(0xFFFF_FFFF)]},
          {"pairSum", [{:con, "Pair", "pair", [u8.(4), u32.(10)]}]},
          {"mkWide", [u8.(1), u64.(1 <<< 40), u8.(2)]},
          {"mkWide", [u8.(255), u64.(m), u8.(0)]},
          {"wideSum", [{:con, "Wide", "wide", [u8.(3), u64.(100), u8.(4)]}]},
          {"mkNest", [u8.(8), u32.(9), u64.(1 <<< 33)]},
          {"nestN",
           [
             {:con, "Nest", "nest", [{:con, "Pair", "pair", [u8.(1), u32.(2)]}, u64.(1 <<< 33)]}
           ]}
        ]

    assert agree_proto!(dir, "div", funs, reps, cases)
  end

  test "I64 helpers are Thumb-1 and each is emitted only when a run uses it" do
    dir = tmp_dir()

    write_i64!(dir, "iadd", """
    def add64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → addi n m
    """)

    write_i64!(dir, "idiv", """
    def div64 : run Π (+ n : I64) → Π (+ d : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ d : I64) → divi n d
    """)

    write_i64!(dir, "imul", """
    def mulc64 : run Π (+ n : I64) → Π (+ m : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ m : I64) → mulc n m
    """)

    for mode <- [:alloc, :slots] do
      add = lower!(dir, "iadd", mode)
      refute add =~ "muro_slt64"
      refute add =~ "muro_sdiv64"
      refute add =~ "muro_umul64"
      assert_zero_heap(dir, "iadd", add)
      refute_thumb2(add)

      div = lower!(dir, "idiv", mode)
      assert div =~ "muro_sdiv64"
      assert div =~ "muro_udiv64"
      assert div =~ "muro_neg64"
      refute div =~ "muro_urem64"
      refute div =~ "muro_srem64"
      assert_zero_heap(dir, "idiv", div)
      refute_thumb2(div)

      mul = lower!(dir, "imul", mode)
      assert mul =~ "muro_scmul64"
      assert mul =~ "muro_umul64"
      assert mul =~ "muro_sdiv64"
      assert mul =~ "muro_udiv64"
      assert mul =~ "muro_neg64"
      refute mul =~ "muro_srem64"
      refute mul =~ "muro_urem64"
      assert_zero_heap(dir, "imul", mul)
      refute_thumb2(mul)
    end
  end

  @tag timeout: 300_000
  test "I64 layout, signed arithmetic, and route runs agree with the IR" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "i64.muro"), i64_book())

    for mode <- [:alloc, :slots] do
      source = lower!(dir, "i64", mode)
      assert_zero_heap(dir, "i64", source)
      refute_thumb2(source)
    end

    {funs, reps} = image!(Path.join(dir, "i64.muro"))
    i64 = &{:word, :i64, &1}
    u8 = &{:word, :u8, &1}
    u32 = &{:word, :u32, &1}
    u64 = &{:word, :u64, &1}
    min = 1 <<< 63
    m = (1 <<< 64) - 1
    neg32 = (1 <<< 64) - (1 <<< 32)

    # Residues: min, min+1, -2^32, -5, -2, -1, 0, 1, 5, 2^32, max.
    bounds = [min, min + 1, neg32, m - 4, m - 1, m, 0, 1, 5, 1 <<< 32, min - 1]
    bits = [0, 1, m, min, min - 1, 1 <<< 32]
    divn = [min, min + 1, neg32, m - 4, m - 1, m, 0, 1, 2, 5, 1 <<< 32, min - 1]
    divd = [0, 1, m, 2, m - 1, min, min - 1, 1 <<< 32, neg32]

    shifts = [0, 1, 31, 32, 33, 63, 64, 65]

    hold = fn n -> {:con, "Hold", "hold", [i64.(n)]} end
    wide = fn a, n, c -> {:con, "Wide", "wide", [u8.(a), i64.(n), u8.(c)]} end
    pair = fn a, b -> {:con, "Pair64", "pair64", [i64.(a), u32.(b)]} end
    route = fn c -> {:con, "Route", c, []} end

    cases =
      for(n <- bounds, d <- bounds, do: {"add64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"sub64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, do: {"neg64", [i64.(n)]}) ++
        for(n <- bounds, d <- bounds, do: {"mul64", [i64.(n), i64.(d)]}) ++
        for(n <- bits, d <- bits, do: {"and64", [i64.(n), i64.(d)]}) ++
        for(n <- bits, d <- bits, do: {"or64", [i64.(n), i64.(d)]}) ++
        for(n <- bits, d <- bits, do: {"xor64", [i64.(n), i64.(d)]}) ++
        for(n <- bits, do: {"not64", [i64.(n)]}) ++
        for(n <- bounds, d <- bounds, do: {"eq64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"lt64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"le64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"gt64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"ge64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"ne64", [i64.(n), i64.(d)]}) ++
        for(s <- shifts, n <- bounds, do: {"shl#{s}", [i64.(n)]}) ++
        for(s <- shifts, n <- bounds, do: {"shr#{s}", [i64.(n)]}) ++
        for(n <- divn, d <- divd, do: {"div64", [i64.(n), i64.(d)]}) ++
        for(n <- divn, d <- divd, do: {"rem64", [i64.(n), i64.(d)]}) ++
        for(n <- [min, m, 0, 5], d <- [0, 1, m, 2], do: {"qOr0", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"cadd64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"csub64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, d <- bounds, do: {"cmul64", [i64.(n), i64.(d)]}) ++
        for(n <- bounds, do: {"asU64i", [i64.(n)]}) ++
        for(n <- bounds, do: {"asU32i", [i64.(n)]}) ++
        for(n <- bounds, do: {"asU8i", [i64.(n)]}) ++
        for(n <- bounds, do: {"asI64u", [u64.(n)]}) ++
        for(n <- [0, 1, 255], do: {"asI8", [u8.(n)]}) ++
        for(n <- [0, 1, 255, 1 <<< 31, 0xFFFF_FFFF], do: {"asI32", [u32.(n)]}) ++
        [
          {"nat0", []},
          {"nat1", []},
          {"nat32", []},
          {"nat63", []},
          {"natM1", []},
          {"nat64", []},
          {"none64", []},
          {"passedNone", []},
          {"some64", [i64.(0)]},
          {"some64", [i64.(min)]},
          {"some64", [i64.(m)]},
          {"passedSome", [i64.(min)]},
          {"take64", [:none]},
          {"take64", [{:some, i64.(0)}]},
          {"take64", [{:some, i64.(min)}]},
          {"take64", [{:some, i64.(m)}]},
          {"idOpt", [:none]},
          {"idOpt", [{:some, i64.(min)}]},
          {"idOpt", [{:some, i64.(1 <<< 40)}]},
          {"mkHold", [i64.(min)]},
          {"mkHold", [i64.(m)]},
          {"unHold", [hold.(0)]},
          {"unHold", [hold.(min)]},
          {"unHold", [hold.(m)]},
          {"mkWide", [u8.(1), i64.(min), u8.(2)]},
          {"mkWide", [u8.(255), i64.(m), u8.(0)]},
          {"wideSum", [wide.(3, 100, 4)]},
          {"wideSum", [wide.(255, min, 1)]},
          {"mkPair", [i64.(min), u32.(7)]},
          {"pairSum", [pair.(min, 3)]},
          {"pairSum", [pair.(m, 0xFFFF_FFFF)]},
          {"sum3", [i64.(min), i64.(1), i64.(m)]},
          {"sum4", [i64.(1), i64.(min), i64.(m), i64.(5)]},
          {"sum4", [i64.(m), i64.(m), i64.(min), i64.(1 <<< 32)]},
          {"mix", [u32.(1), i64.(m), u64.(min), u32.(4)]},
          {"mix", [u32.(0xFFFF_FFFF), i64.(min), u64.(m), u32.(0)]},
          {"pack", [u32.(1), i64.(min), i64.(m)]},
          {"pack", [u32.(0x8000_0000), i64.(1 <<< 32), i64.(m - 1)]},
          {"rtIdNum", [route.("rt-none")]},
          {"rtIdNum", [route.("rt-id")]},
          {"rtIdNum", [route.("rt-bad")]},
          {"step4", [i64.(0)]},
          {"step4", [i64.(min)]},
          {"step4", [i64.(m)]},
          {"routeIdn", [i64.(m)]},
          {"routeIdn", [i64.(0)]},
          {"routeIdn", [i64.(min)]},
          {"routeIdn", [i64.(5)]},
          {"routeStep", [route.("rt-none")]},
          {"routeStep", [route.("rt-id")]},
          {"routeStep", [route.("rt-bad")]}
        ]

    assert agree_proto!(dir, "i64", funs, reps, cases)
  end

  test "a byte literal shared by two functions is one COMDAT group" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "lits.muro"), """
    def isGet : run Π (+ s : Slice) → WBool :=
      λ (+ s : Slice) → sliceEq s b"GET "

    def isGetToo : run Π (+ s : Slice) → WBool :=
      λ (+ s : Slice) → sliceEq s b"GET "
    """)

    source = lower!(dir, "lits", :alloc)
    digest = :crypto.hash(:sha256, "GET ") |> Base.encode16(case: :lower)
    lab = "muro_b_" <> digest

    assert [_] = Regex.scan(~r/^\.section \.rodata\.muro_b_/m, source)
    assert source =~ ~s(.section .rodata.#{lab},"aG",%progbits,#{lab},comdat)
    assert [_] = Regex.scan(~r/^\.weak muro_b_/m, source)
    assert [_] = Regex.scan(~r/^#{lab}:$/m, source)
    assert function_text(source, "isGet") =~ lab
    assert function_text(source, "isGetToo") =~ lab
    assemble!(dir, "lits.s")
  end

  test "a folded run internal closed word is an immediate, not a call" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "lim.muro"), """
    def lim : run internal U64 := toU64 4096

    def withLim : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → addi x lim
    """)

    source = lower!(dir, "lim", :alloc)
    refute source =~ ~r/^lim:/m
    text = function_text(source, "withLim")
    refute text =~ ~r/\bbl\b/
    refute text =~ "lim"
    # 4096 is 16 << 8.
    assert text =~ ~r/movs (r\d+), #16\n\s+lsls \1, \1, #8\n/
    assemble!(dir, "lim.s")
  end

  test "a fold step named step0 stays distinct from a source run" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "fold.muro"), """
    def len : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (acc : U64) → addi acc (toU64 1))
          s

    def step0 : run U64 :=
      toU64 7
    """)

    source = lower!(dir, "fold", :alloc)
    assert source =~ "muro_fold_step0"
    assert function_text(source, "step0") =~ "movs r0, #7"
    refute function_text(source, "step0") =~ "muro_fold_step0"

    {funs, reps} = image!(Path.join(dir, "fold.muro"))

    cases = [
      {"len", [{:bytes, ""}]},
      {"len", [{:bytes, "a"}]},
      {"len", [{:bytes, "abc"}]},
      {"len", [{:bytes, "0123456789"}]},
      {"step0", []}
    ]

    agree_proto!(dir, "fold", funs, reps, cases)
    assert_zero_heap(dir, "fold", source)
  end

  # Sixteen live U32s do not fit in r0–r6, r12, and r8–r11. The sum is a
  # leaf, so the epilogue is `bx lr`. The fold is a loop. `nest` is a
  # separate Nat book: it recurses on `suc`. The same calls under the
  # slot lowering print the same result.
  test "a leaf under register pressure spills, and the slot image agrees" do
    dir = tmp_dir()
    names = Enum.map(?a..?p, &<<&1>>)

    params = Enum.map_join(names, " → ", &"Π (+ #{&1} : U32)")
    binders = Enum.map_join(names, " → ", &"λ (+ #{&1} : U32)")

    body =
      Enum.reduce(Enum.reverse(names), fn n, acc -> "addi #{n} (#{acc})" end)

    File.write!(Path.join(dir, "press.muro"), """
    def press : run #{params} → U32 :=
      #{binders} → #{body}

    def sum : run Π (+ s : Slice) → U32 :=
      λ (+ s : Slice) →
        sliceFold U32 (toU32 0) (λ (b : U8) → λ (_rest : Slice) → λ (a : U32) → addi a (asU32 b)) s
    """)

    alloc = lower!(dir, "press", :alloc)
    press = function_text(alloc, "press")
    assert press =~ "bx lr"
    refute press =~ "\n  bl "
    assert press =~ ~r/str r[0-7], \[sp/

    sum = function_text(alloc, "sum")
    assert sum =~ ~r/(^|\s)b \.Lp/

    File.write!(Path.join(dir, "nest.muro"), """
    def nest : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => 0
          | suc k => suc (nest k)
    """)

    nest_src = lower!(dir, "nest", :alloc)
    nest = function_text(nest_src, "nest")
    assert nest =~ "push {lr"
    assert nest =~ "bl nest"

    nest_main = """
      push {r4, lr}
      movs r0, #5
      bl muro_from_u64
      bl nest
      bl muro_to_u64
      bl print_one
      pop {r4, pc}
    """

    assert nat_agree!(dir, "nest", nest_main) == "5\n"

    u32 = &{:word, :u32, &1}
    vals = Enum.with_index(names, 1) |> Enum.map(fn {_, i} -> u32.(i) end)

    cases = [
      {"press", vals},
      {"sum", [{:bytes, ""}]},
      {"sum", [{:bytes, "abc"}]},
      {"sum", [{:bytes, "\x00\xff"}]}
    ]

    {funs, reps} = image!(Path.join(dir, "press.muro"))
    got = assert_cases(dir, "press", funs, reps, cases)
    lower!(dir, "press", :slots)
    assert proto_out(dir, "press", funs, reps, cases) == got
  end

  # sameTwice stores the two stack words once and the second call reads
  # them. joined stores the changed word again after the arm that added
  # 7, and skips the word both arms left in place. foldSame is the loop:
  # the accumulator and the cursor change, so those stack words are
  # stored on every pass. Skipping one of those stores changes the sum.
  test "a callee reads stack arguments after a skipped store, a join, and a loop" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "reuse.muro"), """
    def add2 : run Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → Π (+ d : U32) → Π (+ e : U32) → Π (+ f : U32) → U32 :=
      λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) → λ (+ d : U32) → λ (+ e : U32) → λ (+ f : U32) →
        addi a (addi b (addi c (addi d (addi e f))))

    def sameTwice : run Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → Π (+ d : U32) → Π (+ e : U32) → Π (+ f : U32) → U32 :=
      λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) → λ (+ d : U32) → λ (+ e : U32) → λ (+ f : U32) →
        addi (add2 a b c d e f) (add2 a b c d e f)

    def joined : run Π (+ p : U32) → Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → Π (+ d : U32) → Π (+ e : U32) → Π (+ f : U32) → U32 :=
      λ (+ p : U32) → λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) → λ (+ d : U32) → λ (+ e : U32) → λ (+ f : U32) →
        addi
          (match (eqi p (toU32 0)) motive (λ _ → U32)
            | wtrue => add2 a b c d e f
            | wfalse => add2 a b c d (addi e (toU32 7)) f)
          (add2 a b c d e f)

    def foldSame : run Π (+ c0 : U32) → Π (+ c1 : U32) → Π (+ c2 : U32) → Π (+ c3 : U32) → Π (+ same : U32) → Π (+ s : Slice) → U32 :=
      λ (+ c0 : U32) → λ (+ c1 : U32) → λ (+ c2 : U32) → λ (+ c3 : U32) → λ (+ same : U32) → λ (+ s : Slice) →
        sliceFold U32 (toU32 0)
          (λ (b : U8) → λ (_r : Slice) → λ (a : U32) →
            addi (addi a (asU32 b)) (addi same (addi c0 (addi c1 (addi c2 c3)))))
          s
    """)

    u32 = &{:word, :u32, &1}
    six = Enum.map([1, 2, 3, 4, 5, 6], u32)

    cases = [
      {"sameTwice", six},
      {"joined", [u32.(0) | six]},
      {"joined", [u32.(1) | six]},
      {"foldSame", [u32.(1), u32.(2), u32.(3), u32.(4), u32.(10), {:bytes, <<1, 2>>}]}
    ]

    {funs, reps} = image!(Path.join(dir, "reuse.muro"))
    agree_proto!(dir, "reuse", funs, reps, cases)
  end

  # hold keeps seven words across tick, so it uses r8-r11. wrap keeps
  # its own eight words across that call. A restore that puts the wrong
  # word back changes wrap's sum.
  test "high registers survive a callee that also keeps values in them" do
    dir = tmp_dir()
    params = Enum.map_join(0..7, " → ", &"Π (+ a#{&1} : U32)")
    binders = Enum.map_join(0..7, " → ", &"λ (+ a#{&1} : U32)")
    rest = Enum.reduce(7..1//-1, "a1", fn i, acc -> "addi a#{i} (#{acc})" end)

    File.write!(Path.join(dir, "highs.muro"), """
    def tick : run Π (+ x : U32) → U32 :=
      λ (+ x : U32) → addi x (toU32 1)

    def hold : run #{params} → U32 :=
      #{binders} → addi (tick a0) (#{rest})

    def wrap : run #{params} → U32 :=
      #{binders} → addi (hold a0 a1 a2 a3 a4 a5 a6 a7) (addi a0 (#{rest}))
    """)

    u32 = &{:word, :u32, &1}
    args = Enum.map(1..8, u32)
    {funs, reps} = image!(Path.join(dir, "highs.muro"))
    agree_proto!(dir, "highs", funs, reps, [{"hold", args}, {"wrap", args}])
  end

  # Sixteen words do not fit in the register pool, so some stack
  # arguments stay in the incoming slot. The far frame pushes that
  # slot past 1020. Reading the wrong slot changes the sum.
  test "pinned incoming stack arguments keep the caller's words, including past 1020" do
    dir = tmp_dir()
    n = 260
    names = Enum.map_join(0..(n - 1), " ", &"f#{&1}")
    fields = Enum.map_join(0..(n - 1), " → ", &"Π (+ f#{&1} : U32)")
    zeros = Enum.map_join(0..(n - 1), " ", fn _ -> "(toU32 0)" end)
    params = Enum.map_join(0..15, " → ", &"Π (+ a#{&1} : U32)")
    binders = Enum.map_join(0..15, " → ", &"λ (+ a#{&1} : U32)")
    near = Enum.reduce(15..1//-1, "a0", fn i, acc -> "addi a#{i} (#{acc})" end)
    far = Enum.reduce(15..0//-1, "f259", fn i, acc -> "addi a#{i} (#{acc})" end)

    File.write!(Path.join(dir, "pinned.muro"), """
    unboxed data Far : Type where
      far : #{fields} → Far

    def mkFar : run Far :=
      far #{zeros}

    def pinNear : run #{params} → U32 :=
      #{binders} → #{near}

    def pinFar : run #{params} → U32 :=
      #{binders} →
        match mkFar motive (λ _ → U32)
          | far #{names} => #{far}
    """)

    source = lower!(dir, "pinned", :alloc)
    far_text = function_text(source, "pinFar")
    assert incoming_base(far_text) > 1020
    assert far_text =~ ~r/ldr r\d+, \[r7, #/

    u32 = &{:word, :u32, &1}
    args = Enum.map(1..16, u32)
    {funs, reps} = image!(Path.join(dir, "pinned.muro"))
    agree_proto!(dir, "pinned", funs, reps, [{"pinNear", args}, {"pinFar", args}])
  end

  # looped stores one stack word before the loop and the body agrees, so
  # the store in the loop is skipped and sum1 still reads the word.
  # loopRedef changes the word, so the store in the loop has to run.
  # smash writes the outgoing word and is not a known callee, so the
  # following store runs. top and mid each keep five words in r6 and
  # r8-r11, which is two save batches, and each calls a function that
  # writes those registers.
  test "a loop, an unknown call, and a multi-batch restore return the caller's words" do
    dir = tmp_dir()

    sum1 =
      alloc_fun("sum1", ".Ls1", 0, ["sum1"], [
        {:bind, :x, {:in, 0}},
        {:ret, [{:x, 0}]}
      ])

    looped =
      alloc_fun("looped", ".Llp", 4, ["sum1"], [
        {:bind, :n, {:reg, 0}},
        {:bind, :a, {:reg, 1}},
        {:bind, :acc, {:reg, 2}},
        {:sout, :a, 0},
        {:label, "Lloop"},
        {:op, [], [:n], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :eq, "Ldone"},
        {:sout, :a, 0},
        {:call, "sum1", [], [{:got, 0}]},
        {:op, [:acc], [:acc, :got], 0, &add_regs/3},
        {:op, [:n], [:n], 0, &dec_reg/3},
        {:br, :al, "Lloop"},
        {:label, "Ldone"},
        {:ret, [{:acc, 0}]}
      ])

    redef =
      alloc_fun("loopRedef", ".Lrd", 4, ["sum1"], [
        {:bind, :n, {:reg, 0}},
        {:bind, :a, {:reg, 1}},
        {:bind, :acc, {:reg, 2}},
        {:sout, :a, 0},
        {:label, "Lredef"},
        {:op, [], [:n], 0, fn _, [r], _ -> ["  cmp r#{r}, #0"] end},
        {:br, :eq, "LredefDone"},
        {:op, [:a], [:a], 0, &inc_reg/3},
        {:sout, :a, 0},
        {:call, "sum1", [], [{:got, 0}]},
        {:op, [:acc], [:acc, :got], 0, &add_regs/3},
        {:op, [:n], [:n], 0, &dec_reg/3},
        {:br, :al, "Lredef"},
        {:label, "LredefDone"},
        {:ret, [{:acc, 0}]}
      ])

    smashed =
      alloc_fun("smashRet", ".Lsm", 4, ["sum1"], [
        {:bind, :a, {:reg, 0}},
        {:sout, :a, 0},
        {:call, "smash", [], []},
        {:sout, :a, 0},
        {:call, "sum1", [], [{:got, 0}]},
        {:ret, [{:got, 0}]}
      ])

    five = [
      {:bind, :v0, {:reg, 0}},
      {:bind, :v1, {:reg, 1}},
      {:bind, :v2, {:reg, 2}},
      {:bind, :v3, {:reg, 3}},
      {:bind, :v4, {:in, 0}}
    ]

    mid =
      alloc_fun(
        "mid",
        ".Lmid",
        0,
        [],
        five ++
          [{:call, "trash", [], []}] ++
          weigh(:s, [:v0, :v1, :v2, :v3, :v4]) ++ [{:ret, [{:s, 0}]}],
        [4, 5]
      )

    top =
      alloc_fun(
        "top",
        ".Ltop",
        4,
        ["mid"],
        five ++
          [
            {:sout, :v4, 0},
            {:call, "mid",
             [{:v0, {:reg, 0}}, {:v1, {:reg, 1}}, {:v2, {:reg, 2}}, {:v3, {:reg, 3}}], [{:m, 0}]}
          ] ++
          weigh(:s, [:v0, :v1, :v2, :v3, :v4]) ++
          [{:op, [:s], [:s, :m], 0, &add_regs/3}, {:ret, [{:s, 0}]}],
        [4, 5]
      )

    hand_src = """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb
    #{sum1}
    #{looped}
    #{redef}
    #{smashed}
    #{mid}
    #{top}
    #{smash_text()}
    #{trash_text()}
    """

    File.write!(Path.join(dir, "hand.s"), hand_src)

    main = """
      push {r4, lr}
      sub sp, #8
      movs r0, #3
      movs r1, #5
      movs r2, #0
      bl looped
      bl put_hex32
      bl put_nl
      movs r0, #3
      movs r1, #5
      movs r2, #0
      bl loopRedef
      bl put_hex32
      bl put_nl
      movs r0, #5
      bl smashRet
      bl put_hex32
      bl put_nl
      movs r0, #1
      movs r1, #2
      movs r2, #3
      movs r3, #4
      movs r4, #5
      str r4, [sp]
      bl mid
      bl put_hex32
      bl put_nl
      movs r0, #1
      movs r1, #2
      movs r2, #3
      movs r3, #4
      movs r4, #5
      str r4, [sp]
      bl top
      bl put_hex32
      bl put_nl
      add sp, #8
      pop {r4, pc}
    """

    weight = 1 + (2 <<< 4) + (3 <<< 8) + (4 <<< 12) + (5 <<< 16)

    assert run_proto!(dir, "hand", main, "") ==
             Enum.map_join([15, 21, 5, weight, weight + weight], "", &hex_line/1)
  end

  test "a Nat used after a call is kept in a callee-saved register" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "live.muro"), """
    def live : run Π (n : Nat) → Π (+ m : Nat) → Nat :=
      λ (n : Nat) → λ (+ m : Nat) → plus m (suc (plus n m))
    """)

    source = lower!(dir, "live", :alloc)
    assert function_text(source, "live") =~ "push {r4"

    main = """
      push {r4, lr}
      movs r0, #2
      bl muro_from_u64
      movs r4, r0
      movs r0, #3
      bl muro_from_u64
      movs r1, r0
      movs r0, r4
      bl live
      bl muro_to_u64
      bl print_one
      pop {r4, pc}
    """

    assert nat_agree!(dir, "live", main) == "9\n"
  end

  test "the slot image and the allocated image agree on the asm fixtures" do
    dir = tmp_dir()
    File.cp!("examples/half_ok.muro", Path.join(dir, "half_ok.muro"))

    half = """
      push {r4, r5, r6, lr}
      movs r0, #4
      bl muro_from_u64
      bl half
      bl muro_to_u64
      movs r4, r0
      movs r0, #2
      bl muro_from_u64
      movs r5, r0
      movs r0, #3
      bl muro_from_u64
      movs r1, r0
      movs r0, r5
      bl plus
      bl muro_to_u64
      movs r1, r0
      movs r0, r4
      bl print_pair
      pop {r4, r5, r6, pc}
    """

    assert nat_agree!(dir, "half_ok", half) == "2 5\n"

    File.cp!("examples/internal_ok.muro", Path.join(dir, "internal_ok.muro"))

    inc = """
      push {r4, lr}
      movs r0, #4
      bl muro_from_u64
      bl inc
      bl muro_to_u64
      bl print_one
      pop {r4, pc}
    """

    assert nat_agree!(dir, "internal_ok", inc) == "5\n"

    File.cp!("examples/fnv_slice.muro", Path.join(dir, "fnv_slice.muro"))
    {funs, reps} = image!(Path.join(dir, "fnv_slice.muro"))
    u32 = &{:word, :u32, &1}
    u8 = &{:word, :u8, &1}

    fnv = [
      {"hashEmpty", []},
      {"hashA", []},
      {"offset", []},
      {"hash", [{:bytes, ""}]},
      {"hash", [{:bytes, "a"}]},
      {"hash", [{:bytes, "hello"}]},
      {"mix", [u32.(2_166_136_261), u8.(97)]}
    ]

    assert agree_proto!(dir, "fnv_slice", funs, reps, fnv)

    File.write!(
      Path.join(dir, "words.muro"),
      File.read!("test/fixtures/asm_words.muro") <>
        """
        def scanSum : run Π (+ s : Slice) → U64 :=
          λ (+ s : Slice) →
            match (scan s) motive (λ _ → U64)
              | acc n marks view => addi (muli n (toU64 65536)) (addi (muli marks (toU64 256)) (sliceLen view))
        """
    )

    {funs, reps} = image!(Path.join(dir, "words.muro"))
    u64 = &{:word, :u64, &1}
    text = "Host: a:b\nX: y\n\nbody"

    words = [
      {"mix",
       [
         u8.(200),
         u64.(0xDEADBEEF_12345678),
         u8.(100),
         u64.(0x0123_4567_89AB_CDEF),
         {:bytes, "abcdef"},
         u8.(255)
       ]},
      {"bsum", [{:bytes, text}]},
      {"bsum", [{:bytes, ""}]},
      {"bcount", [{:bytes, text}, u8.(10)]},
      {"scanSum", [{:bytes, text}]},
      {"scanSum", [{:bytes, ""}]},
      {"getAt", [{:bytes, "xyz"}, u64.(2)]},
      {"getAt", [{:bytes, "xyz"}, u64.(3)]},
      {"lit", [{:bytes, "GET "}]},
      {"lit", [{:bytes, "PUT"}]},
      {"ops8", [u8.(200), u8.(3)]},
      {"ops32", [u32.(0x8000_0000), u32.(7)]},
      {"views", [{:bytes, "ab:cd"}, u64.(1), u64.(2)]},
      {"sh64", [u64.(0x8000_0001_F00D_0003)]}
    ]

    assert agree_proto!(dir, "words", funs, reps, words)
  end

  test "ws frame and upgrade emit and assemble, including their Nat runs" do
    for {file, stem, names} <- [
          {"frame.muro", "frame", @nat_wrappers},
          {"upgrade.muro", "upgrade", ~w(upgradeOf)}
        ] do
      dir = tmp_dir()
      File.cp!(Path.join(@ws, file), Path.join(dir, "#{stem}.muro"))

      for mode <- [:alloc, :slots] do
        source = lower!(dir, stem, mode)
        assert_zero_heap(dir, stem, source)

        for name <- names do
          assert source =~ ".global #{name}\n"
        end
      end
    end
  end

  test "headLen and codeOk match the IR, on the bytes those books state" do
    dir = tmp_dir()
    File.cp!(Path.join(@ws, "frame.muro"), Path.join(dir, "frame.muro"))
    {funs, reps} = image!(Path.join(dir, "frame.muro"))
    role = fn name -> {:con, "Role", name, []} end

    cases = [
      {"headLen", [{:bytes, <<0x81, 0x05, 0x48, 0x65, 0x6C, 0x6C, 0x6F>>}, role.("roleClient")]},
      {"headLen", [{:bytes, <<0x82, 0x7E, 0x01, 0x00>>}, role.("roleClient")]},
      {"headLen",
       [
         {:bytes, <<0x82, 0x7F, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00>>},
         role.("roleClient")
       ]},
      {"headLen",
       [{:bytes, <<0x82, 0xFE, 0xFF, 0xFF, 0x01, 0x02, 0x03, 0x04>>}, role.("roleServer")]},
      {"codeOk", [{:nat, 1001}]},
      {"codeOk", [{:nat, 1014}]},
      {"codeOk", [{:nat, 0}]}
    ]

    assert agree_proto!(dir, "frame", funs, reps, cases)
  end

  # A mixed book: Nat is a checked word beside a U8 run. Small values
  # are compared with Muro.IR.Eval. Library plus and times are Peano
  # recursion there, so a large argument is compared with the integer
  # on both images. Overflow is a separate test: Eval returns the
  # unbounded natural and does not trap.
  test "Nat arithmetic, matching, and conversions agree with the IR" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "natp.muro"), nat_proto_book())
    source = lower!(dir, "natp", :alloc)
    plus = function_text(source, "plus")
    assert plus =~ "adds "
    assert plus =~ "adcs "
    assert plus =~ "bl muro_trap"
    refute plus =~ "bl plus"
    times = function_text(source, "times")
    assert times =~ "bl muro_nmul64"
    refute times =~ "bl times"
    refute source =~ "arena"
    refute source =~ "muro_suc:"

    {funs, reps} = image!(Path.join(dir, "natp.muro"))
    nat = &{:nat, &1}
    u8 = &{:word, :u8, &1}
    u64 = &{:word, :u64, &1}
    max = (1 <<< 64) - 1
    m32 = (1 <<< 32) - 1

    cases = [
      {"zed", []},
      {"five", []},
      {"inc", [nat.(0)]},
      {"inc", [nat.(m32)]},
      {"inc", [nat.(max - 1)]},
      {"add", [nat.(0), nat.(5)]},
      {"add", [nat.(4), nat.(9)]},
      {"add3", [nat.(1), nat.(2), nat.(3)]},
      {"pred1", [nat.(0)]},
      {"pred1", [nat.(1)]},
      {"pred1", [nat.(1 <<< 32)]},
      {"shadow", [nat.(7), nat.(0)]},
      {"shadow", [nat.(7), nat.(1)]},
      {"shadow", [nat.(7), nat.(1 <<< 32)]},
      {"mul", [nat.(0), nat.(5)]},
      {"mul", [nat.(5), nat.(0)]},
      {"mul", [nat.(6), nat.(7)]},
      {"via", [nat.(3)]},
      {"widen", [u8.(255)]},
      {"narrow", [nat.((1 <<< 32) + 0xFF)]},
      {"round", [u64.(0x0123456789ABCDEF)]},
      {"pack", [nat.(5)]},
      {"getn", [{:con, "Box", "box", [nat.(6), u8.(7)]}]}
    ]

    assert agree_proto!(dir, "natp", funs, reps, cases)

    words = [
      {"add", [nat.(m32), nat.(m32)], nat.(m32 * 2)},
      {"add", [nat.(1 <<< 63), nat.((1 <<< 63) - 1)], nat.(max)},
      {"mul", [nat.(m32), nat.(m32)], nat.(m32 * m32)},
      {"mul", [nat.((1 <<< 32) + 1), nat.(m32)], nat.(max)},
      {"mul", [nat.(0), nat.(max)], nat.(0)},
      {"mul", [nat.(max), nat.(1)], nat.(max)},
      {"mul", [nat.(1 <<< 63), nat.(1)], nat.(1 <<< 63)}
    ]

    assert agree_words!(dir, "natp", funs, reps, words)
  end

  # bkpt #0 in muro_trap escalates to HardFault on qemu-system-arm with
  # no debugger. The harness prints TRAP from that handler and exits.
  # A fitting call prints OK, so a harness that faults before the call
  # cannot pass both.
  test "suc, plus, and times trap on 64-bit overflow" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "natp.muro"), nat_proto_book())
    max = (1 <<< 64) - 1

    traps = [
      {"inc", nat_call("inc", [max])},
      {"add", nat_call("add", [max, 1])},
      {"mul 2^32", nat_call("mul", [1 <<< 32, 1 <<< 32])},
      {"mul 2^63", nat_call("mul", [1 <<< 63, 2])},
      {"mul max", nat_call("mul", [max, 2])},
      {"mul cross", nat_call("mul", [(1 <<< 32) + 1, 1 <<< 32])},
      {"pack", pack_call(max)}
    ]

    for mode <- [:alloc, :slots] do
      lower!(dir, "natp", mode)
      assert run_trap!(dir, "natp", nat_call("inc", [0])) == "OK\n"

      for {label, call} <- traps do
        assert run_trap!(dir, "natp", call) == "TRAP\n", "#{mode} #{label}"
      end
    end
  end

  test "a copy of times is the checked multiply, and a different body stays recursive" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "ren.muro"), """
    def mult : run internal Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => 0
          | suc mp => plus n (mult n mp)

    def mul : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) → mult n m

    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)
    """)

    ren = lower!(dir, "ren", :alloc)
    assert function_text(ren, "mult") =~ "bl muro_nmul64"
    refute function_text(ren, "mult") =~ "bl mult"

    File.write!(Path.join(dir, "odd.muro"), """
    def times : run internal Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => n
          | suc mp => plus n (times n mp)

    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)
    """)

    odd = lower!(dir, "odd", :alloc)
    assert function_text(odd, "times") =~ "bl times"
    refute function_text(odd, "times") =~ "muro_nmul64"

    File.write!(Path.join(dir, "rec.muro"), """
    def plus : run internal Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => n
          | suc k => suc (plus n k)

    def times : run internal Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => 0
          | suc mp => plus n (times n mp)

    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)
    """)

    rec = lower!(dir, "rec", :alloc)
    assert function_text(rec, "plus") =~ "bl plus"
    assert function_text(rec, "times") =~ "bl times"
    refute rec =~ "muro_nmul64"

    File.write!(Path.join(dir, "wide.muro"), """
    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)

    def big : run Nat := 18446744073709551616
    """)

    {:ok, book} = Muro.Load.file(Path.join(dir, "wide.muro"), [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert Muro.Emit.Asm.render(book, "wide") == {:error, Muro.Emit.NatPrim.numeral_error()}
  end

  test "two prefixed books link, and a skipped Unit run is absent" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "http.muro"), """
    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)
    """)

    File.write!(Path.join(dir, "ws.muro"), """
    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 2)

    def tick : run Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n

    def wrap : run Unit := tt
    """)

    {_http, http_err} = emit_asm_opts!(dir, "http", ["--asm-prefix", "http_"])
    assert http_err == ""
    {_ws, ws_err} = emit_asm_opts!(dir, "ws", ["--asm-skip-unsupported", "--asm-prefix", "ws_"])
    assert ws_err == "asm: skipped wrap: asm:scope: run wrap: result has layout Unit\n"

    http = File.read!(Path.join(dir, "http.s"))
    ws = File.read!(Path.join(dir, "ws.s"))
    assert http =~ ".global http_has\n"
    assert ws =~ ".global ws_has\n"
    assert ws =~ "@ skipped: wrap: asm:scope: run wrap: result has layout Unit"
    assert ws =~ ".global ws_tick\n"
    refute ws =~ ~r/(?m)^wrap:$/
    refute ws =~ "ws_wrap"
    refute ws =~ "muro_suc:"
    refute http =~ "\nhas:"
    refute ws =~ "\nhas:"

    File.write!(Path.join(dir, "link.ld"), @linker)

    File.write!(
      Path.join(dir, "harness.s"),
      proto_harness(
        """
          push {lr}
          movs r0, #3
          bl http_has
          bl put_hex32
          bl put_nl
          movs r0, #3
          bl ws_has
          bl put_hex32
          bl put_nl
          pop {pc}
        """,
        ""
      )
    )

    assemble!(dir, "harness.s")
    assemble!(dir, "http.s")
    assemble!(dir, "ws.s")
    link_objs!(dir, ["harness.o", "http.o", "ws.o"])

    http_nm = nm!(dir, ["http.o"])
    ws_nm = nm!(dir, ["ws.o"])
    elf = nm!(dir, ["prog.elf"])
    assert http_nm =~ "http_has"
    assert ws_nm =~ "ws_has"
    assert elf =~ "http_has"
    assert elf =~ "ws_has"
    refute ws_nm =~ ~r/\bwrap\b/
    refute elf =~ ~r/\bwrap\b/
    assert nm!(dir, ["-u", "http.o"]) == ""
    assert nm!(dir, ["-u", "ws.o"]) == ""
    refute http_nm =~ ".L"
    refute ws_nm =~ ".L"

    {out, status} = qemu!(dir)
    assert status == 0, out
    assert out == "00000004\n00000005\n"
  end

  test "runs named after assembler keywords keep their directives under a prefix and run" do
    dir = tmp_dir()
    names = ~w(unified comdat cortex thumb function object progbits word syntax)

    runs =
      names
      |> Enum.with_index(1)
      |> Enum.map_join("\n", fn {n, i} ->
        "def #{n} : run Π (n : U8) → U8 :=\n  λ (n : U8) → addi n (toU8 #{i})\n"
      end)

    File.write!(Path.join(dir, "kw.muro"), """
    #{runs}
    def lit : run Π (+ s : Slice) → WBool :=
      λ (+ s : Slice) → sliceEq s b"GET "
    """)

    {path, stderr} = emit_asm_opts!(dir, "kw", ["--asm-prefix", "kw_"])
    assert stderr == ""
    File.cp!(Path.join(dir, "kw.muro"), Path.join(dir, "kwplain.muro"))
    {plain_path, _} = emit_asm_opts!(dir, "kwplain", [])
    prefixed = File.read!(path)
    plain = File.read!(plain_path)

    # Every directive line that carries no symbol is the same text.
    fixed = ~r/^\s*(\.syntax|\.cpu|\.arch|\.thumb$|\.thumb_func|\.align|\.text$)/m
    assert Regex.scan(fixed, plain) == Regex.scan(fixed, prefixed)

    assert length(Regex.scan(~r/,%progbits,/, prefixed)) ==
             length(Regex.scan(~r/,%progbits,/, plain))

    assert prefixed =~ ".syntax unified\n"
    assert prefixed =~ ".cpu cortex-m0\n"
    assert prefixed =~ ~r/,comdat\n/
    assert prefixed =~ ~r/\.type kw_unified, %function\n/
    refute prefixed =~ ~r/(\.syntax|\.cpu|\.arch|,|%)\s*kw_/

    for n <- ~w(unified comdat cortex function object progbits) do
      assert prefixed =~ ".global kw_#{n}\n"
    end

    for n <- ~w(word syntax thumb) do
      assert prefixed =~ ".global kw_muro_#{n}\n"
    end

    File.write!(Path.join(dir, "link.ld"), @linker)

    File.write!(
      Path.join(dir, "harness.s"),
      proto_harness(
        """
          push {lr}
          movs r0, #10
          bl kw_unified
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_comdat
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_cortex
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_function
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_object
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_progbits
          bl put_hex32
          bl put_nl
          movs r0, #10
          bl kw_muro_word
          bl put_hex32
          bl put_nl
          pop {pc}
        """,
        ""
      )
    )

    assemble!(dir, "harness.s")
    assemble!(dir, "kw.s")
    link_objs!(dir, ["harness.o", "kw.o"])
    assert nm!(dir, ["-u", "kw.o"]) == ""
    {out, status} = qemu!(dir)
    assert status == 0, out
    assert out == "0000000b\n0000000c\n0000000d\n0000000f\n00000010\n00000011\n00000012\n"
  end

  test "a prefixed Nat book runs on QEMU" do
    dir = tmp_dir()
    File.cp!("examples/half_ok.muro", Path.join(dir, "half_pref.muro"))
    {path, stderr} = emit_asm_opts!(dir, "half_pref", ["--asm-prefix", "nat_"])
    assert stderr == ""
    source = File.read!(path)
    labels = defined_asm_labels(source)
    assert labels != []

    assert Enum.all?(
             labels,
             &(String.starts_with?(&1, "nat_") or String.starts_with?(&1, ".Lnat_"))
           )

    assert Enum.any?(labels, &String.starts_with?(&1, ".Lnat_"))
    refute Enum.any?(labels, &String.starts_with?(&1, "nat_."))

    main = """
      push {r4, r5, r6, lr}
      movs r0, #4
      bl nat_muro_from_u64
      bl nat_half
      bl nat_muro_to_u64
      movs r4, r0
      movs r0, #2
      bl nat_muro_from_u64
      movs r5, r0
      movs r0, #3
      bl nat_muro_from_u64
      movs r1, r0
      movs r0, r5
      bl nat_plus
      bl nat_muro_to_u64
      movs r1, r0
      movs r0, r4
      bl print_pair
      pop {r4, r5, r6, pc}
    """

    File.write!(Path.join(dir, "link.ld"), @linker)

    File.write!(
      Path.join(dir, "harness.s"),
      String.replace(harness(main), "bl muro_reset", "bl nat_muro_reset")
    )

    assemble!(dir, "harness.s")
    assemble!(dir, "half_pref.s")
    link_objs!(dir, ["harness.o", "half_pref.o"])
    assert nm!(dir, ["-u", "half_pref.o"]) == ""
    {out, status} = qemu!(dir)
    assert status == 0, out
    assert out == "2 5\n"
  end

  defp shift_book(counts) do
    Enum.map_join(counts, "\n", fn n ->
      """

      def shl#{n} : run Π (+ x : U64) → U64 := λ (+ x : U64) → shli x #{n}

      def shr#{n} : run Π (+ x : U64) → U64 := λ (+ x : U64) → shri x #{n}
      """
    end)
  end

  defp big_book(k) do
    fields = Enum.map_join(0..(k - 1), " → ", &"Π (+ f#{&1} : U64)")
    names = Enum.map_join(0..(k - 1), " ", &"f#{&1}")
    mk = Enum.map_join(0..(k - 1), " ", &"(addi (muli x (toU64 #{&1 + 2})) (toU64 #{&1}))")

    sum =
      Enum.reduce((k - 1)..0//-1, "(toU64 0)", fn i, acc ->
        "(addi (muli f#{i} (toU64 #{i + 1})) #{acc})"
      end)

    """

    unboxed data Big : Type where
      big : #{fields} → Big

    def mkBig : run Π (+ x : U64) → Big :=
      λ (+ x : U64) → big #{mk}

    def bigSum : run Π (+ b : Big) → U64 :=
      λ (+ b : Big) → match b motive (λ _ → U64) | big #{names} => #{sum}

    def roundBig : run Π (+ x : U64) → U64 :=
      λ (+ x : U64) → bigSum (mkBig x)

    def tailOf : run Π (+ b : Big) → Π (+ y : U64) → U64 :=
      λ (+ b : Big) → λ (+ y : U64) → match b motive (λ _ → U64) | big #{names} => xori f#{k - 1} y

    def pickBig : run Π (+ x : U64) → Π (+ y : U64) → U64 :=
      λ (+ x : U64) → λ (+ y : U64) → tailOf (mkBig x) y

    def scanSum : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        match (scan s) motive (λ _ → U64)
          | acc n marks view => addi (muli n (toU64 65536)) (addi (muli marks (toU64 256)) (sliceLen view))
    """
  end

  defp image!(path) do
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book)
    {funs, Muro.IR.Rep.of_book(book)}
  end

  defp ok!({:ok, v}), do: v

  defp con(c), do: {:con, elem(c, 0), elem(c, 1), []}

  defp ctors(reps, data) do
    {:enum, cs} = Map.fetch!(reps, data)
    Enum.map(cs, &{data, &1})
  end

  defp tag(reps, {:con, d, c, []}) do
    {:enum, cs} = Map.fetch!(reps, d)
    <<?A + Enum.find_index(cs, &(&1 == c))>>
  end

  defp hex32(n), do: n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(8, "0")
  defp hex64(n), do: hex32(n >>> 32) <> hex32(n &&& 0xFFFFFFFF)

  defp evidence_bytes(text) do
    text
    |> String.split("\n")
    |> Enum.filter(&(&1 =~ ": evidence"))
    |> Enum.flat_map(fn line ->
      Regex.scan(~r/b"((?:[^"\\]|\\.)*)"/, line) |> Enum.map(&unescape(Enum.at(&1, 1)))
    end)
  end

  defp unescape(s), do: unescape(s, <<>>)
  defp unescape(<<>>, acc), do: acc

  defp unescape(<<"\\x", h::binary-size(2), rest::binary>>, acc),
    do: unescape(rest, acc <> <<String.to_integer(h, 16)>>)

  defp unescape(<<"\\n", rest::binary>>, acc), do: unescape(rest, acc <> "\n")
  defp unescape(<<"\\r", rest::binary>>, acc), do: unescape(rest, acc <> "\r")
  defp unescape(<<"\\t", rest::binary>>, acc), do: unescape(rest, acc <> "\t")
  defp unescape(<<"\\0", rest::binary>>, acc), do: unescape(rest, acc <> <<0>>)
  defp unescape(<<"\\", c, rest::binary>>, acc), do: unescape(rest, acc <> <<c>>)
  defp unescape(<<c, rest::binary>>, acc), do: unescape(rest, acc <> <<c>>)

  defp write_i64!(dir, stem, body) do
    File.write!(Path.join(dir, "#{stem}.muro"), body)
  end

  # Signed division and long multiply are helpers. A mnemonic of that
  # name would be Thumb-2, which this image does not emit.
  defp refute_thumb2(source) do
    refute source =~ ~r/^\s+(sdiv|udiv|smull|umull|mls|smlal|umlal|mla)\b/m
  end

  defp i64_book do
    shifts =
      for {op, name} <- [{"shli", "shl"}, {"shri", "shr"}],
          s <- [0, 1, 31, 32, 33, 63, 64, 65] do
        """
        def #{name}#{s} : run Π (+ n : I64) → I64 :=
          λ (+ n : I64) → #{op} n #{s}
        """
      end
      |> Enum.join("\n")

    nats =
      for {n, name} <- [
            {0, "nat0"},
            {1, "nat1"},
            {1 <<< 32, "nat32"},
            {1 <<< 63, "nat63"},
            {(1 <<< 64) - 1, "natM1"},
            {1 <<< 64, "nat64"}
          ] do
        "def #{name} : run I64 := toI64 #{n}\n"
      end
      |> Enum.join()

    """
    data Hold : Type where
      hold : Π (+ n : I64) → Hold

    data Wide : Type where
      wide : Π (+ a : U8) → Π (+ n : I64) → Π (+ c : U8) → Wide

    unboxed data Pair64 : Type where
      pair64 : Π (+ a : I64) → Π (+ b : U32) → Pair64

    data Route : Type where
      rt-none : Route
      rt-id : Route
      rt-bad : Route

    def add64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → addi n m

    def sub64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → subi n m

    def neg64 : run Π (+ n : I64) → I64 :=
      λ (+ n : I64) → subi (toI64 0) n

    def mul64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → muli n m

    def and64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → andi n m

    def or64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → ori n m

    def xor64 : run Π (+ n : I64) → Π (+ m : I64) → I64 :=
      λ (+ n : I64) → λ (+ m : I64) → xori n m

    def not64 : run Π (+ n : I64) → I64 :=
      λ (+ n : I64) → noti n

    def eq64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) → eqi n m

    def lt64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) → lti n m

    def le64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) → lei n m

    def gt64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) → lti m n

    def ge64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) → lei m n

    def ne64 : run Π (+ n : I64) → Π (+ m : I64) → WBool :=
      λ (+ n : I64) → λ (+ m : I64) →
        match (eqi n m) motive (λ _ → WBool) | wtrue => wfalse | wfalse => wtrue

    #{shifts}
    def div64 : run Π (+ n : I64) → Π (+ d : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ d : I64) → divi n d

    def rem64 : run Π (+ n : I64) → Π (+ d : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ d : I64) → remi n d

    def qOr0 : run Π (+ n : I64) → Π (+ d : I64) → I64 :=
      λ (+ n : I64) → λ (+ d : I64) →
        match (divi n d) motive (λ _ → I64) | wsome q => q | wnone => toI64 0

    def cadd64 : run Π (+ n : I64) → Π (+ m : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ m : I64) → addc n m

    def csub64 : run Π (+ n : I64) → Π (+ m : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ m : I64) → subc n m

    def cmul64 : run Π (+ n : I64) → Π (+ m : I64) → Opt I64 :=
      λ (+ n : I64) → λ (+ m : I64) → mulc n m

    def asU64i : run Π (+ n : I64) → U64 :=
      λ (+ n : I64) → asU64 n

    def asU32i : run Π (+ n : I64) → U32 :=
      λ (+ n : I64) → asU32 n

    def asU8i : run Π (+ n : I64) → U8 :=
      λ (+ n : I64) → asU8 n

    def asI64u : run Π (+ n : U64) → I64 :=
      λ (+ n : U64) → asI64 n

    def asI8 : run Π (+ n : U8) → I64 :=
      λ (+ n : U8) → asI64 n

    def asI32 : run Π (+ n : U32) → I64 :=
      λ (+ n : U32) → asI64 n

    #{nats}
    def none64 : run Opt I64 := wnone

    def some64 : run Π (+ n : I64) → Opt I64 :=
      λ (+ n : I64) → wsome n

    def take64 : run Π (+ o : Opt I64) → I64 :=
      λ (+ o : Opt I64) →
        match o motive (λ _ → I64) | wsome n => n | wnone => toI64 0

    def idOpt : run Π (+ o : Opt I64) → Opt I64 :=
      λ (+ o : Opt I64) → o

    def passedNone : run Opt I64 := idOpt wnone

    def passedSome : run Π (+ n : I64) → Opt I64 :=
      λ (+ n : I64) → idOpt (wsome n)

    def mkHold : run Π (+ n : I64) → Hold :=
      λ (+ n : I64) → hold n

    def unHold : run Π (+ h : Hold) → I64 :=
      λ (+ h : Hold) → match h motive (λ _ → I64) | hold n => n

    def mkWide : run Π (+ a : U8) → Π (+ n : I64) → Π (+ c : U8) → Wide :=
      λ (+ a : U8) → λ (+ n : I64) → λ (+ c : U8) → wide a n c

    def wideSum : run Π (+ w : Wide) → I64 :=
      λ (+ w : Wide) →
        match w motive (λ _ → I64)
          | wide a n c => addi n (addi (asI64 a) (asI64 c))

    def mkPair : run Π (+ a : I64) → Π (+ b : U32) → Pair64 :=
      λ (+ a : I64) → λ (+ b : U32) → pair64 a b

    def pairSum : run Π (+ p : Pair64) → I64 :=
      λ (+ p : Pair64) →
        match p motive (λ _ → I64) | pair64 a b => addi a (asI64 b)

    def sum3 : run Π (+ a : I64) → Π (+ b : I64) → Π (+ c : I64) → I64 :=
      λ (+ a : I64) → λ (+ b : I64) → λ (+ c : I64) → addi (addi a b) c

    def sum4 : run Π (+ a : I64) → Π (+ b : I64) → Π (+ c : I64) → Π (+ d : I64) → I64 :=
      λ (+ a : I64) → λ (+ b : I64) → λ (+ c : I64) → λ (+ d : I64) →
        addi (addi (addi a b) c) d

    def mix : run Π (+ a : U32) → Π (+ b : I64) → Π (+ c : U64) → Π (+ d : U32) → U64 :=
      λ (+ a : U32) → λ (+ b : I64) → λ (+ c : U64) → λ (+ d : U32) →
        addi (addi (addi (asU64 a) (asU64 b)) c) (asU64 d)

    def pack : run Π (+ a : U32) → Π (+ b : I64) → Π (+ c : I64) → I64 :=
      λ (+ a : U32) → λ (+ b : I64) → λ (+ c : I64) → addi (addi (asI64 a) b) c

    def rtIdNum : run Π (+ r : Route) → I64 :=
      λ (+ r : Route) →
        match r motive (λ _ → I64)
          | rt-none => toI64 0
          | rt-id => toI64 1
          | rt-bad => subi (toI64 0) (toI64 1)

    def step4 : run Π (+ n : I64) → I64 :=
      λ (+ n : I64) → addi n (toI64 4)

    def routeIdn : run Π (+ n : I64) → I64 :=
      λ (+ n : I64) →
        match (lti n (toI64 0)) motive (λ _ → I64)
          | wtrue => toI64 0
          | wfalse => n

    def routeStep : run Π (+ r : Route) → I64 :=
      λ (+ r : Route) → routeIdn (step4 (rtIdNum r))
    """
  end

  # No arena, no Nat runtime, no semihosting, and nothing undefined: the
  # object links against no library.
  defp assert_zero_heap(dir, stem, source) do
    for word <- ~w(arena muro_suc muro_zero_obj muro_reset bkpt svc) do
      refute source =~ word, "#{stem}.s mentions #{word}"
    end

    assemble!(dir, "#{stem}.s")

    {out, 0} =
      System.cmd(tool!("arm-none-eabi-nm"), ["-u", "#{stem}.o"], cd: dir, stderr_to_stdout: true)

    assert out == "", "undefined symbols in #{stem}.o:\n#{out}"
  end

  # Each case is one call from the harness, with arguments placed by a
  # second, independent reading of AAPCS. The result is printed as hex
  # words and compared with Muro.IR.Eval on the same image.
  defp assert_cases(dir, stem, funs, reps, cases) do
    out = proto_out(dir, stem, funs, reps, cases)
    expected = ir_text(funs, reps, cases)
    got = String.split(out, "\n")
    want = String.split(expected, "\n")

    bad =
      [cases, got, want]
      |> Enum.zip()
      |> Enum.with_index()
      |> Enum.reject(fn {{_c, g, w}, _i} -> g == w end)
      |> Enum.take(5)
      |> Enum.map_join("\n", fn {{c, g, w}, i} ->
        "case #{i} #{inspect(c, limit: 8)}\n  qemu #{g}\n  ir   #{w}"
      end)

    assert bad == "", bad
    assert out == expected
    out
  end

  defp agree_proto!(dir, stem, funs, reps, cases) do
    lower!(dir, stem, :alloc)
    alloc = assert_cases(dir, stem, funs, reps, cases)
    lower!(dir, stem, :slots)
    assert proto_out(dir, stem, funs, reps, cases) == alloc
  end

  # rows are {name, args, integer result}. Both images print that result.
  defp agree_words!(dir, stem, funs, reps, rows) do
    cases = Enum.map(rows, fn {f, args, _want} -> {f, args} end)
    sigs = sigs(funs)

    expected =
      Enum.map_join(rows, "", fn {f, _args, want} ->
        {_lays, ret} = Map.fetch!(sigs, f)
        Enum.map_join(encode(want, ret, reps), "", &hex32/1) <> "\n"
      end)

    lower!(dir, stem, :alloc)
    alloc = proto_out(dir, stem, funs, reps, cases)
    assert alloc == expected
    lower!(dir, stem, :slots)
    assert proto_out(dir, stem, funs, reps, cases) == alloc
  end

  defp ir_text(funs, reps, cases) do
    sigs = sigs(funs)

    Enum.map_join(cases, "", fn {f, args} ->
      {_lays, ret} = Map.fetch!(sigs, f)

      vals =
        Enum.map(args, fn
          {:ram, b} -> {:bytes, b}
          v -> v
        end)

      v = ok!(Muro.IR.Eval.call(funs, f, vals))
      Enum.map_join(encode(v, ret, reps), "", &hex32/1) <> "\n"
    end)
  end

  defp proto_out(dir, stem, funs, reps, cases) do
    sigs = sigs(funs)

    {chunks, {_i, data}} =
      Enum.map_reduce(cases, {0, []}, fn {f, args}, {i, data} ->
        {lays, ret} = Map.fetch!(sigs, f)
        {code, data} = case_asm(f, args, lays, ret, reps, i, data)
        {code, {i + 1, data}}
      end)

    # The calls run in groups so one main stays a short image.
    chunks
    |> Enum.chunk_every(400)
    |> Enum.map_join("", fn group ->
      main =
        "  push {r4, r5, r6, r7, lr}\n" <>
          sp_adjust("sub", 1020) <>
          Enum.join(group) <>
          sp_adjust("add", 1020) <> "  pop {r4, r5, r6, r7, pc}\n"

      run_proto!(dir, stem, main, Enum.join(Enum.reverse(data)))
    end)
  end

  defp sigs(funs) do
    Map.new(funs, &{&1.name, {Enum.map(&1.params, fn p -> Muro.IR.param_lay(p) end), &1.ret}})
  end

  defp lower!(dir, stem, mode) do
    path = Path.join(dir, "#{stem}.muro")
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, source} = Muro.Emit.Asm.render(book, stem, lowering: mode)
    File.write!(Path.join(dir, "#{stem}.s"), source)
    source
  end

  defp nat_agree!(dir, stem, main) do
    lower!(dir, stem, :slots)
    slots = run_asm!(dir, stem, main)
    lower!(dir, stem, :alloc)
    alloc = run_asm!(dir, stem, main)
    assert slots == alloc
    alloc
  end

  defp function_text(source, name) do
    case Regex.run(~r/(?:^|\n)#{name}:\n(.*?)(?:\n\.size |\n(?:\.global |\.text)|\z)/s, source) do
      [_, body] -> body
      _ -> flunk("no function #{name}")
    end
  end

  # 1020 + 20 is a multiple of 8. The result region starts at 512.
  @res 512

  defp sp_adjust(op, bytes) do
    String.duplicate("  #{op} sp, #508\n", div(bytes, 508)) <>
      if(rem(bytes, 508) > 0, do: "  #{op} sp, ##{rem(bytes, 508)}\n", else: "")
  end

  defp case_asm(f, args, lays, ret, reps, i, data) do
    {vals, data} =
      args
      |> Enum.with_index()
      |> Enum.map_reduce(data, fn {arg, j}, data ->
        case arg do
          {:bytes, b} ->
            lab = ".Lv#{i}_#{j}"
            {[{:label, lab}, byte_size(b)], ["#{lab}:\n  .byte #{bytes_list(b)}\n" | data]}

          {:ram, b} ->
            lab = ".Lv#{i}_#{j}"
            {{:ram, lab, byte_size(b)}, ["#{lab}:\n  .byte #{bytes_list(b)}\n" | data]}

          v ->
            {v, data}
        end
      end)

    hidden = shape(ret, reps) |> elem(2) == :mem

    words =
      Enum.zip(vals, lays)
      |> Enum.map(fn
        {{:ram, _lab, n}, :slice} -> [{:label, "rambuf"}, n]
        {[_, _] = ws, :slice} -> ws
        {v, lay} -> encode(v, lay, reps)
      end)

    copy =
      Enum.flat_map(vals, fn
        {:ram, lab, n} ->
          [
            "  ldr r0, =#{lab}",
            "  ldr r1, =rambuf",
            "  ldr r2, =#{n}",
            "0:",
            "  cmp r2, #0",
            "  beq 9f",
            "  ldrb r3, [r0]",
            "  strb r3, [r1]",
            "  adds r0, #1",
            "  adds r1, #1",
            "  subs r2, #1",
            "  b 0b",
            "9:"
          ]

        _ ->
          []
      end)

    locs = test_aapcs(lays, if(hidden, do: 1, else: 0), reps)

    {stack, regs} =
      Enum.zip(locs, words)
      |> Enum.flat_map(fn {ls, ws} -> Enum.zip(ls, ws) end)
      |> Enum.split_with(&match?({{:stack, _}, _}, &1))

    put = fn
      r, {:label, lab} -> "  ldr #{r}, =#{lab}"
      r, n -> "  ldr #{r}, =#{n}"
    end

    {w, _, cls} = shape(ret, reps)

    print =
      case cls do
        :mem ->
          [
            "  movs r4, r0",
            "  movs r5, ##{w}",
            "8:",
            "  ldr r0, [r4]",
            "  adds r4, #4",
            "  bl put_hex32",
            "  subs r5, #1",
            "  bne 8b"
          ]

        _ when ret == :slice ->
          [
            "  movs r4, r0",
            "  movs r5, r1",
            "  movs r0, r1",
            "  bl put_hex32",
            "5:",
            "  cmp r5, #0",
            "  beq 6f",
            "  ldrb r0, [r4]",
            "  bl put_hex32",
            "  adds r4, #1",
            "  subs r5, #1",
            "  b 5b",
            "6:"
          ]

        _ when w == 2 ->
          ["  movs r4, r1", "  bl put_hex32", "  movs r0, r4", "  bl put_hex32"]

        _ ->
          ["  bl put_hex32"]
      end

    code =
      ["  @ case #{i}: #{f}"] ++
        copy ++
        Enum.flat_map(stack, fn {{:stack, off}, w} ->
          [put.("r0", w), "  str r0, [sp, ##{off}]"]
        end) ++
        Enum.map(regs, fn {{:reg, r}, w} -> put.("r#{r}", w) end) ++
        if(hidden, do: ["  add r0, sp, ##{@res}"], else: []) ++
        ["  bl #{f}"] ++ print ++ ["  bl put_nl", "  b 7f", "  .ltorg", "7:"]

    {Enum.join(code, "\n") <> "\n", data}
  end

  defp bytes_list(""), do: "0"
  defp bytes_list(b), do: b |> :binary.bin_to_list() |> Enum.join(", ")

  defp encode({:word, k, n}, _lay, _reps) when k in [:u64, :i64],
    do: [n &&& 0xFFFFFFFF, n >>> 32]

  defp encode({:nat, n}, :nat, _reps) when is_integer(n) and n >= 0,
    do: [n &&& 0xFFFFFFFF, n >>> 32]

  defp encode({:word, _k, n}, _lay, _reps), do: [n]
  defp encode(true, _lay, _reps), do: [1]
  defp encode(false, _lay, _reps), do: [0]

  defp encode(:none, lay, reps) do
    {w, _, _} = shape(lay, reps)
    List.duplicate(0, w)
  end

  defp encode({:some, v}, {:opt, p} = lay, reps) do
    payload = encode(v, p, reps)

    case shape(lay, reps) do
      {4, 8, :mem} -> [1, 0 | payload]
      _ -> [1 | payload]
    end
  end

  defp encode({:bytes, b}, :slice, _reps), do: [byte_size(b) | :binary.bin_to_list(b)]

  defp encode({:con, d, c, fields}, _lay, reps) do
    case Map.fetch!(reps, d) do
      {:enum, cs} ->
        [Enum.find_index(cs, &(&1 == c))]

      {kind, [{^c, _fs}]} when kind in [:value, :boxed] ->
        {placed, words, _align} = struct_layout(d, reps)
        zero = List.duplicate(0, words)

        Enum.zip(fields, placed)
        |> Enum.reduce(zero, fn {v, {_name, lay, off}}, acc ->
          ws = encode(v, lay, reps)
          Enum.slice(acc, 0, off) ++ ws ++ Enum.slice(acc, (off + length(ws))..-1//1)
        end)
    end
  end

  # AAPCS, read independently of asm_proto.ex: each live field takes
  # whole words, a U64 or an I64 starts at an even word, and a struct
  # holding either is a whole number of 8-byte units.
  defp struct_layout(d, reps) do
    {kind, [{_c, fs}]} = Map.fetch!(reps, d)
    if kind not in [:value, :boxed], do: flunk("#{d} is not a flat struct")

    {placed, {words, align}} =
      Enum.map_reduce(fs, {0, 4}, fn {name, lay, _}, {off, al} ->
        {w, a, _} = shape(lay, reps)
        off = if a == 8, do: off + rem(off, 2), else: off
        {{name, lay, off}, {off + w, max(al, a)}}
      end)

    {placed, if(align == 8, do: words + rem(words, 2), else: words), align}
  end

  defp shape(lay, _reps) when lay in [:u8, :u32, :wbool], do: {1, 4, :r1}
  defp shape(k, _reps) when k in [:u64, :i64, :nat], do: {2, 8, :r2}
  defp shape(:slice, _reps), do: {2, 4, :r2}
  defp shape({:opt, :opaque}, _reps), do: {2, 4, :r2}

  defp shape({:opt, p}, reps) do
    case shape(p, reps) do
      {1, _, :r1} -> {2, 4, :r2}
      {2, 8, :r2} -> {4, 8, :mem}
      other -> flunk("opt of #{inspect(other)}")
    end
  end

  defp shape({:data, d}, reps) do
    case Map.fetch!(reps, d) do
      {:enum, _} ->
        {1, 4, :r1}

      {kind, [{_, _}]} when kind in [:value, :boxed] ->
        case struct_layout(d, reps) do
          {_, 1, 4} -> {1, 4, :r1}
          {_, w, a} -> {w, a, :mem}
        end
    end
  end

  defp test_aapcs(lays, ncrn0, reps) do
    {locs, _} =
      Enum.map_reduce(lays, {ncrn0, 0}, fn lay, {ncrn, nsaa} ->
        {w, a, _} = shape(lay, reps)
        ncrn = if a == 8 and rem(ncrn, 2) == 1 and ncrn < 4, do: ncrn + 1, else: ncrn

        cond do
          ncrn + w <= 4 ->
            {Enum.map(0..(w - 1), &{:reg, ncrn + &1}), {ncrn + w, nsaa}}

          ncrn < 4 and nsaa == 0 ->
            {Enum.map(0..(w - 1), fn i ->
               if ncrn + i < 4, do: {:reg, ncrn + i}, else: {:stack, 4 * (ncrn + i - 4)}
             end), {4, 4 * (ncrn + w - 4)}}

          true ->
            nsaa = if a == 8, do: div(nsaa + 7, 8) * 8, else: nsaa
            {Enum.map(0..(w - 1), &{:stack, nsaa + 4 * &1}), {4, nsaa + 4 * w}}
        end
      end)

    locs
  end

  defp nat_proto_book do
    """
    def zed : run Nat := 0

    def five : run Nat := 5

    def inc : run Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n

    def add : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) → plus n m

    def add3 : run Π (a : Nat) → Π (b : Nat) → Π (c : Nat) → Nat :=
      λ (a : Nat) → λ (b : Nat) → λ (c : Nat) → plus (plus a b) c

    def pred1 : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => 0
          | suc m => m

    def shadow : run Π (m : Nat) → Π (k : Nat) → Nat :=
      λ (m : Nat) → λ (k : Nat) →
        match k motive (λ _ → Nat)
          | 0 => m
          | suc m => m

    def times : run internal Π (+n : Nat) → Π (m : Nat) → Nat :=
      λ (+n : Nat) → λ (m : Nat) →
        match m motive (λ _ → Nat)
          | 0 => 0
          | suc mp => plus n (times n mp)

    def mul : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) → times n m

    def via : run Π (+n : Nat) → Nat :=
      λ (+n : Nat) → plus (suc n) (suc n)

    def widen : run Π (n : U8) → Nat :=
      λ (n : U8) → toNat n

    def narrow : run Π (n : Nat) → U32 :=
      λ (n : Nat) → toU32 n

    def round : run Π (n : U64) → U64 :=
      λ (n : U64) → toU64 (toNat n)

    data Box : Type where
      box : Π (n : Nat) → Π (t : U8) → Box

    def pack : run Π (n : Nat) → Box :=
      λ (n : Nat) → box (suc n) (toU8 7)

    def getn : run Π (b : Box) → Nat :=
      λ (b : Box) → match b motive (λ _ → Nat) | box n _ => n

    def has : run Π (n : U8) → U8 :=
      λ (n : U8) → addi n (toU8 1)
    """
  end

  defp nat_call(name, args) do
    loads =
      args
      |> Enum.with_index()
      |> Enum.flat_map(fn {n, i} ->
        ["  ldr r#{i * 2}, =#{n &&& 0xFFFFFFFF}", "  ldr r#{i * 2 + 1}, =#{n >>> 32}"]
      end)

    Enum.join(loads ++ ["  bl #{name}"], "\n") <> "\n"
  end

  # pack returns a struct, so r0 is the hidden result pointer and the
  # Nat arrives in r2/r3.
  defp pack_call(n) do
    """
      ldr r0, =rambuf
      ldr r2, =#{n &&& 0xFFFFFFFF}
      ldr r3, =#{n >>> 32}
      bl pack
    """
  end

  defp run_trap!(dir, stem, call) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), trap_harness(call))
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    link!(dir, stem)
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
  end

  defp trap_harness(call) do
    """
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
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .
      .ltorg

    .align 2
    .type HardFault_Handler, %function
    .thumb_func
    HardFault_Handler:
      movs r0, #4
      ldr r1, =trap_msg
      bkpt #0xAB
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .
      .ltorg

    .align 2
    .type main, %function
    .thumb_func
    main:
      push {lr}
    #{call}
      movs r0, #4
      ldr r1, =ok_msg
      bkpt #0xAB
      pop {pc}
      .ltorg

    .section .rodata
    .align 2
    trap_msg:
      .asciz "TRAP\\n"
    ok_msg:
      .asciz "OK\\n"

    .section .bss
    .align 3
    rambuf:
      .space 16
    """
  end

  defp run_proto!(dir, stem, main, data) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), proto_harness(main, data))
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    link!(dir, stem)
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
  end

  defp proto_harness(main, data) do
    """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb

    .section .vectors, "a"
    .align 2
    .word _stack_top
    .word Reset_Handler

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
      ldr r0, =line
      ldr r1, =cursor
      str r0, [r1]
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .
      .ltorg

    .align 2
    .type main, %function
    .thumb_func
    main:
    #{main}
      .ltorg

    .align 2
    .type put_char, %function
    .thumb_func
    put_char:
      ldr r1, =cursor
      ldr r2, [r1]
      strb r0, [r2]
      adds r2, #1
      str r2, [r1]
      bx lr
      .ltorg

    .align 2
    .type put_tag, %function
    .thumb_func
    put_tag:
      adds r0, #65
      b put_char

    .align 2
    .type put_nl, %function
    .thumb_func
    put_nl:
      push {r4, lr}
      movs r0, #10
      bl put_char
      movs r0, #0
      bl put_char
      ldr r1, =line
      ldr r2, =cursor
      str r1, [r2]
      movs r0, #4
      bkpt #0xAB
      pop {r4, pc}
      .ltorg

    .align 2
    .type put_hex32, %function
    .thumb_func
    put_hex32:
      push {r4, r5, r6, lr}
      movs r4, r0
      movs r5, #28
    .Lhex:
      movs r0, r4
      lsrs r0, r0, r5
      movs r1, #15
      ands r0, r1
      cmp r0, #10
      blo .Ldigit
      adds r0, #39
    .Ldigit:
      adds r0, #48
      bl put_char
      subs r5, #4
      bpl .Lhex
      pop {r4, r5, r6, pc}

    .align 2
    .type put_hex64, %function
    .thumb_func
    put_hex64:
      push {r4, lr}
      movs r4, r0
      movs r0, r1
      bl put_hex32
      movs r0, r4
      bl put_hex32
      pop {r4, pc}

    .section .rodata
    #{data}
    .section .bss
    .align 2
    cursor:
      .space 4
    rambuf:
      .space 64
    line:
      .space 1024
    """
  end

  defp emit_asm!(dir, name) do
    path = Path.join(dir, "#{name}.muro")
    out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"]) end)
    s = Path.join(dir, "#{name}.s")
    assert out =~ s
    assert File.regular?(s)
    s
  end

  defp emit_asm_opts!(dir, name, flags) do
    path = Path.join(dir, "#{name}.muro")

    {out, err} =
      capture_both(fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", "asm" | flags])
      end)

    s = Path.join(dir, "#{name}.s")
    assert out =~ s
    assert File.regular?(s)
    {s, err}
  end

  defp capture_both(fun) do
    parent = self()

    err =
      capture_io(:stderr, fn ->
        send(parent, {:stdout, capture_io(fun)})
      end)

    assert_received {:stdout, out}
    {out, err}
  end

  defp defined_asm_labels(source) do
    source
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^([A-Za-z_.][A-Za-z0-9_.]*):$/, String.trim(line)) do
        [_, name] -> [name]
        _ -> []
      end
    end)
  end

  defp alloc_fun(name, prefix, out_bytes, known, ops, reserved \\ []) do
    spec = %{
      name: name,
      export: true,
      prefix: prefix,
      ops: ops,
      mems: [],
      out_bytes: out_bytes,
      known: MapSet.new(known),
      reserved: reserved
    }

    {:ok, text} = Muro.Emit.AsmAlloc.lower(spec)
    text
  end

  defp add_regs([d], [a, g], _) do
    base = if d == a, do: [], else: ["  movs r#{d}, r#{a}"]
    base ++ ["  adds r#{d}, r#{g}"]
  end

  defp dec_reg([d], [s], _) do
    if d == s, do: ["  subs r#{d}, #1"], else: ["  subs r#{d}, r#{s}, #1"]
  end

  defp inc_reg([d], [s], _) do
    if d == s, do: ["  adds r#{d}, #1"], else: ["  adds r#{d}, r#{s}, #1"]
  end

  # dest = s0 + (s1 << 4) + (s2 << 8) + ... The shifts are 0, 4, 8, ...
  defp weigh(dest, sources) do
    [{first, 0} | rest] = Enum.zip(sources, Enum.map(0..(length(sources) - 1), &(&1 * 4)))

    start = [
      {:op, [dest], [first], 0, fn [d], [a], _ -> ["  movs r#{d}, r#{a}"] end}
    ]

    Enum.reduce(rest, start, fn {v, sh}, ops ->
      ops ++
        [
          {:op, [dest], [dest, v], 0,
           fn [d], [a, b], _ ->
             base = if d == a, do: [], else: ["  movs r#{d}, r#{a}"]
             base ++ ["  lsls r#{b}, r#{b}, ##{sh}", "  adds r#{d}, r#{b}"]
           end}
        ]
    end)
  end

  defp hex_line(n) do
    hex = n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(8, "0")
    hex <> "\n"
  end

  # Bytes from the entry sp to the first incoming word: the pushes,
  # including the high-register batches, plus the frame subtraction.
  defp incoming_base(text) do
    {push, sub} =
      text
      |> String.split("\n")
      |> Enum.map(&String.trim/1)
      |> Enum.reduce_while({0, 0}, fn line, {push, sub} ->
        cond do
          line == "" or String.starts_with?(line, ".") or String.starts_with?(line, "@") or
              String.ends_with?(line, ":") ->
            {:cont, {push, sub}}

          Regex.match?(~r/^push \{/, line) ->
            regs =
              line
              |> String.trim_trailing("}")
              |> String.split("{", parts: 2)
              |> Enum.at(1)
              |> String.split(",")

            {:cont, {push + length(regs) * 4, sub}}

          Regex.match?(~r/^mov r\d+, r\d+$/, line) ->
            {:cont, {push, sub}}

          match?([_, _], Regex.run(~r/^sub sp, #(\d+)$/, line)) ->
            [_, n] = Regex.run(~r/^sub sp, #(\d+)$/, line)
            {:cont, {push, sub + String.to_integer(n)}}

          true ->
            {:halt, {push, sub}}
        end
      end)

    push + sub
  end

  defp smash_text do
    """
    .text
    .align 1
    .global smash
    .type smash, %function
    .thumb_func
    smash:
      movs r0, #99
      str r0, [sp, #0]
      bx lr
    .size smash, .-smash
    """
  end

  # Writes r4-r11 and restores them. The caller's multi-batch epilogue
  # is what puts the caller's own words back after this returns.
  defp trash_text do
    """
    .text
    .align 1
    .global trash
    .type trash, %function
    .thumb_func
    trash:
      push {r4, r5, r6, r7, lr}
      mov r4, r8
      mov r5, r9
      mov r6, r10
      mov r7, r11
      push {r4, r5, r6, r7}
      movs r0, #1
      mov r8, r0
      movs r0, #2
      mov r9, r0
      movs r0, #3
      mov r10, r0
      movs r0, #4
      mov r11, r0
      movs r0, #5
      mov r4, r0
      movs r0, #6
      mov r5, r0
      movs r0, #7
      mov r6, r0
      movs r0, #8
      mov r7, r0
      pop {r4, r5, r6, r7}
      mov r8, r4
      mov r9, r5
      mov r10, r6
      mov r11, r7
      pop {r4, r5, r6, r7, pc}
    .size trash, .-trash
    """
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp run_asm!(dir, stem, main) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), harness(main))
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    link!(dir, stem)
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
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
    link_objs!(dir, ["harness.o", "#{stem}.o"])
  end

  defp link_objs!(dir, objs) do
    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf" | objs],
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
      {^port, {:data, data}} ->
        collect(port, acc <> data)

      {^port, {:exit_status, status}} ->
        {acc, status}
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
    path =
      System.find_executable(name) ||
        Enum.find_value(["/opt/homebrew/bin", "/usr/local/bin"], fn dir ->
          candidate = Path.join(dir, name)
          if File.regular?(candidate), do: candidate
        end)

    assert is_binary(path) and File.regular?(path), "#{name} not found"
    path
  end

  defp harness(main) do
    """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb

    .section .vectors, "a"
    .align 2
    .word _stack_top
    .word Reset_Handler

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
      bl muro_reset
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .

    .align 2
    .global main
    .type main, %function
    .thumb_func
    main:
    #{main}
      .ltorg

    .align 2
    .type print_pair, %function
    .thumb_func
    print_pair:
      ldr r2, =msg
      adds r0, #48
      strb r0, [r2, #0]
      movs r3, #32
      strb r3, [r2, #1]
      adds r1, #48
      strb r1, [r2, #2]
      movs r3, #10
      strb r3, [r2, #3]
      movs r3, #0
      strb r3, [r2, #4]
      ldr r1, =msg
      movs r0, #4
      bkpt #0xAB
      bx lr
      .ltorg

    .align 2
    .type print_one, %function
    .thumb_func
    print_one:
      ldr r2, =msg
      adds r0, #48
      strb r0, [r2, #0]
      movs r3, #10
      strb r3, [r2, #1]
      movs r3, #0
      strb r3, [r2, #2]
      ldr r1, =msg
      movs r0, #4
      bkpt #0xAB
      bx lr
      .ltorg

    .section .bss
    .align 2
    msg:
      .space 8
    """
  end
end
