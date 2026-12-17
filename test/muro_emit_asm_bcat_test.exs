defmodule Muro.EmitAsmBcatTest do
  use ExUnit.Case, async: false

  import Bitwise
  import ExUnit.CaptureIO

  # Vendored verbatim from murolang/muro-http at
  # a7533d24177095d768a16cc0d6246ba33c25c22a (priv/muro/http/render.muro).
  @render_fixture "test/fixtures/muro-http/http/render.muro"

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

  @basic_book """
  def plain : run Bytes := b"rodata"

  def parts : run Bytes := bytesCat b"hel" b"lo"

  def emptyBoth : run Bytes := bytesCat b"" b""

  def emptyLeft : run Π (+ s : Bytes) → Bytes :=
    λ (+ s : Bytes) → bytesCat b"" s

  def emptyRight : run Π (+ s : Bytes) → Bytes :=
    λ (+ s : Bytes) → bytesCat s b""

  def emptyMid : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → bytesCat (bytesCat a b"") b

  def nested : run Π (+ a : Bytes) → Π (+ b : Bytes) → Π (+ c : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → λ (+ c : Bytes) →
      bytesCat (bytesCat (bytesCat b"[" a) (bytesCat b":" b)) (bytesCat b"=" (bytesCat c b"]"))

  def branchLit : run Π (+ f : WBool) → Π (+ a : Bytes) → Bytes :=
    λ (+ f : WBool) → λ (+ a : Bytes) →
      match f motive (λ _ → Bytes)
        | wtrue => b"fixed"
        | wfalse => bytesCat a b"!"
  """

  @intermediate_book """
  def wrap : run Π (+ s : Bytes) → Bytes :=
    λ (+ s : Bytes) → bytesCat (bytesCat b"[" s) b"]"

  def wrapPair : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      bytesCat (wrap a) (bytesCat b"+" (wrap b))

  def letReuse : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      (λ (+ x : Bytes) → bytesCat (bytesCat x b"-") x) (bytesCat a b)

  def subCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Slice :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      slice (bytesCat a b) (toU64 1) (toU64 3)

  def untilCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Slice :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      sliceUntil (bytesCat a b) (toU8 58)

  def afterCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Slice :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      sliceAfter (bytesCat a b) (toU8 58)

  def eqCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      match (sliceEq (bytesCat a b) b"ab") motive (λ _ → Bytes)
        | wtrue => b"yes"
        | wfalse => bytesCat a b

  def lenCat : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      match (eqi (bytesLen (bytesCat a b)) (toU64 3)) motive (λ _ → Bytes)
        | wtrue => b"three"
        | wfalse => bytesCat b"other:" (bytesCat a b)

  def rep : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
    λ (n : Nat) → λ (+ s : Bytes) →
      match n motive (λ _ → Bytes)
        | 0 => b""
        | suc m => bytesCat s (rep m s)

  def repLeft : run Π (n : Nat) → Π (+ s : Bytes) → Bytes :=
    λ (n : Nat) → λ (+ s : Bytes) →
      match n motive (λ _ → Bytes)
        | 0 => b""
        | suc m => bytesCat (repLeft m s) s

  data Acc : Type where
    acc : Π (+ n : U64) → Π (+ out : Bytes) → Acc

  def stepOne : run internal Π (+ st : Acc) → Acc :=
    λ (+ st : Acc) →
      match st motive (λ _ → Acc)
        | acc n out => acc (addi n (toU64 1)) (bytesCat b"x" out)

  def foldBuild : run Π (+ src : Bytes) → Bytes :=
    λ (+ src : Bytes) →
      match (sliceFold Acc (acc (toU64 0) b"")
              (λ (_b : U8) → λ (_r : Slice) → λ (st : Acc) → stepOne st)
              src) motive (λ _ → Bytes)
        | acc _ out => bytesCat b"<" (bytesCat out b">")

  def measureBoth : run internal Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → bytesLen (bytesCat a b)

  def viaInternal : run Π (+ a : Bytes) → Π (+ b : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) →
      match (eqi (measureBoth a b) (toU64 4)) motive (λ _ → Bytes)
        | wtrue => b"four"
        | wfalse => bytesCat a b

  def wideJoin : run Π (+ a : Bytes) → Π (+ b : Bytes) → Π (+ c : Bytes) → Π (+ d : Bytes) → Π (+ e : Bytes) → Π (+ f : Bytes) → Bytes :=
    λ (+ a : Bytes) → λ (+ b : Bytes) → λ (+ c : Bytes) → λ (+ d : Bytes) → λ (+ e : Bytes) → λ (+ f : Bytes) →
      bytesCat (bytesCat (bytesCat a b) (bytesCat c d)) (bytesCat e f)

  def callWide : run Π (+ x : Bytes) → Π (+ y : Bytes) → Bytes :=
    λ (+ x : Bytes) → λ (+ y : Bytes) →
      wideJoin (wrap x) b":" (wrap y) b"/" x y
  """

  test "nested concatenations and empty pieces match Muro.IR.Eval on QEMU in alloc and slots" do
    dir = tmp_dir()
    path = Path.join(dir, "basic.muro")
    File.write!(path, @basic_book)
    {funs, reps} = image!(path)

    cases = [
      # Non-bcat run keeps its existing (no-buffer) ABI.
      {"plain", [], nil},
      {"parts", [], 5},
      {"parts", [], 64},
      {"emptyBoth", [], 0},
      {"emptyBoth", [], 16},
      {"emptyLeft", [{:bytes, ""}], 0},
      {"emptyLeft", [{:bytes, "abc"}], 3},
      {"emptyLeft", [{:ram, "ram!"}], 16},
      {"emptyRight", [{:bytes, ""}], 0},
      {"emptyRight", [{:bytes, "\x00\xFFz"}], 3},
      {"emptyMid", [{:bytes, ""}, {:bytes, ""}], 0},
      {"emptyMid", [{:bytes, "hi"}, {:bytes, "there"}], 7},
      {"emptyMid", [{:ram, "A"}, {:bytes, "B"}], 2},
      {"nested", [{:bytes, ""}, {:bytes, ""}, {:bytes, ""}], 4},
      {"nested", [{:bytes, "k"}, {:bytes, "v"}, {:bytes, "w"}], 7},
      {"nested", [{:ram, "foo"}, {:bytes, "bar"}, {:bytes, "baz"}], 13},
      {"branchLit", [true, {:bytes, "ignored"}], 5},
      {"branchLit", [false, {:bytes, "go"}], 3},
      {"branchLit", [false, {:bytes, ""}], 1}
    ]

    agree_bcat!(dir, "basic", funs, reps, cases)

    # Check emitted shape: zero heap, helper present, rodata used, static bounds.
    source = File.read!(Path.join(dir, "basic.s"))
    assert_zero_heap_bcat(dir, "basic", source)
    assert source =~ "muro_bytes_put:"
    assert source =~ "muro_trap:"
    assert source =~ "@ buffer parts: at most 5 bytes\n"
    assert source =~ "@ buffer emptyBoth: at most 0 bytes\n"
    refute source =~ "@ buffer plain:"
    refute source =~ "@ buffer nested:"
  end

  test "intermediate concatenations, nested calls, folds, and recursion match Muro.IR.Eval on QEMU" do
    dir = tmp_dir()
    path = Path.join(dir, "inter.muro")
    File.write!(path, @intermediate_book)
    {funs, reps} = image!(path)
    nat = &{:nat, &1}

    cases = [
      {"wrap", [{:bytes, ""}], 2},
      {"wrap", [{:bytes, "ok"}], 4},
      {"wrapPair", [{:bytes, "a"}, {:bytes, "bc"}], 8},
      {"wrapPair", [{:bytes, ""}, {:bytes, ""}], 5},
      {"letReuse", [{:bytes, "ab"}, {:bytes, "c"}], 10},
      {"letReuse", [{:bytes, ""}, {:bytes, ""}], 1},
      {"subCat", [{:bytes, "he"}, {:bytes, "llo"}], 16},
      {"subCat", [{:bytes, "a"}, {:bytes, ""}], 16},
      {"untilCat", [{:bytes, "ke"}, {:bytes, "y:val"}], 32},
      {"untilCat", [{:bytes, "no"}, {:bytes, "colon"}], 32},
      {"afterCat", [{:bytes, "ke"}, {:bytes, "y:val"}], 32},
      {"afterCat", [{:bytes, "no"}, {:bytes, "colon"}], 32},
      {"eqCat", [{:bytes, "a"}, {:bytes, "b"}], 16},
      {"eqCat", [{:bytes, "x"}, {:bytes, "y"}], 16},
      {"lenCat", [{:bytes, "a"}, {:bytes, "bc"}], 16},
      {"lenCat", [{:bytes, "a"}, {:bytes, "b"}], 16},
      {"rep", [nat.(0), {:bytes, "xy"}], 0},
      {"rep", [nat.(1), {:bytes, "xy"}], 2},
      {"rep", [nat.(4), {:bytes, "xy"}], 8},
      {"rep", [nat.(3), {:bytes, ""}], 0},
      {"repLeft", [nat.(0), {:bytes, "ab"}], 0},
      {"repLeft", [nat.(3), {:bytes, "ab"}], 6},
      {"foldBuild", [{:bytes, ""}], 16},
      {"foldBuild", [{:bytes, "1"}], 16},
      {"foldBuild", [{:bytes, "12345"}], 64},
      {"viaInternal", [{:bytes, "ab"}, {:bytes, "cd"}], 16},
      {"viaInternal", [{:bytes, "a"}, {:bytes, "b"}], 16},
      {"wideJoin",
       [
         {:bytes, "1"},
         {:bytes, "22"},
         {:bytes, "333"},
         {:bytes, "4"},
         {:bytes, "55"},
         {:bytes, "6"}
       ], 10},
      {"callWide", [{:bytes, "hi"}, {:bytes, "ok"}], 64}
    ]

    agree_bcat!(dir, "inter", funs, reps, cases)

    # Exported builders called internally get an internal cursor body.
    alloc_src = lower!(dir, "inter", :alloc)
    assert alloc_src =~ "muro_buf_wrap:"
    assert alloc_src =~ "muro_buf_wideJoin:"
    assert alloc_src =~ "muro_buf_rep:"
    refute alloc_src =~ ".global muro_buf_wrap"
  end

  test "capacity overflow traps via muro_trap on QEMU in alloc and slots" do
    dir = tmp_dir()
    File.write!(Path.join(dir, "basic.muro"), @basic_book)
    File.write!(Path.join(dir, "inter.muro"), @intermediate_book)

    basic_traps = [
      {"parts cap=5 ok", call_parts(5), "OK\n"},
      {"parts cap=4 trap", call_parts(4), "TRAP\n"},
      {"parts cap=0 trap", call_parts(0), "TRAP\n"},
      {"emptyBoth cap=0 ok", call_empty_both(0), "OK\n"},
      {"nested cap=7 ok", call_nested(7), "OK\n"},
      {"nested cap=6 trap (last piece)", call_nested(6), "TRAP\n"},
      {"nested cap=3 trap (middle piece)", call_nested(3), "TRAP\n"},
      {"nested cap=0 trap (first piece)", call_nested(0), "TRAP\n"},
      {"branchLit wtrue cap=5 ok", call_branch(1, 5), "OK\n"},
      {"branchLit wtrue cap=4 trap", call_branch(1, 4), "TRAP\n"}
    ]

    inter_traps = [
      {"letReuse cap=10 ok", call_let_reuse(10), "OK\n"},
      {"letReuse cap=9 trap", call_let_reuse(9), "TRAP\n"},
      {"letReuse cap=2 trap (in let)", call_let_reuse(2), "TRAP\n"},
      {"rep 3*2 cap=6 ok", call_rep(3, 6), "OK\n"},
      {"rep 3*2 cap=5 trap", call_rep(3, 5), "TRAP\n"},
      {"foldBuild 4 cap=16 ok", call_fold_build(16), "OK\n"},
      {"foldBuild 4 cap=15 trap", call_fold_build(15), "TRAP\n"}
    ]

    for mode <- [:alloc, :slots] do
      lower!(dir, "basic", mode)

      for {label, call, want} <- basic_traps do
        assert run_trap!(dir, "basic", call) == want, "#{mode} basic #{label}"
      end

      lower!(dir, "inter", mode)

      for {label, call, want} <- inter_traps do
        assert run_trap!(dir, "inter", call) == want, "#{mode} inter #{label}"
      end
    end
  end

  test "http/render.muro emits, assembles, reports static bounds, and matches Muro.IR.Eval on QEMU" do
    dir = tmp_dir()
    path = Path.join(dir, "render.muro")
    File.cp!(@render_fixture, path)

    {stdout, stderr} =
      capture_both(fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"])
      end)

    s_path = Path.join(dir, "render.s")
    assert stdout == s_path <> "\n"

    assert stderr ==
             Enum.join(
               [
                 "asm: buffer httpCode: at most 210 bytes (output at most 20 bytes)",
                 "asm: buffer httpCL: at most 248 bytes (output at most 38 bytes)",
                 "asm: buffer httpDeclared: at most 248 bytes (output at most 38 bytes)"
               ],
               "\n"
             ) <> "\n"

    source = File.read!(s_path)
    assert_zero_heap_bcat(dir, "render", source)
    assert source =~ "@ buffer httpCode: at most 210 bytes (output at most 20 bytes)\n"
    assert source =~ "@ buffer httpCL: at most 248 bytes (output at most 38 bytes)\n"
    assert source =~ "@ buffer httpDeclared: at most 248 bytes (output at most 38 bytes)\n"
    refute source =~ "@ buffer httpDate:"
    refute source =~ "@ buffer httpRender:"

    {funs, reps} = image!(path)
    u64 = &{:word, :u64, &1}
    max_u64 = (1 <<< 64) - 1
    date = {:bytes, "Sun, 06 Nov 1994 08:49:37 GMT"}
    ct = {:bytes, "Content-Type: text/plain; charset=utf-8\r\n"}
    empty = {:bytes, ""}

    cases = [
      # Non-bcat runs keep their existing ABI (no leading buffer argument).
      {"httpConn", [u64.(0)], nil},
      {"httpConn", [u64.(1)], nil},
      {"httpBody", [{:bytes, "hello"}, u64.(0)], nil},
      {"httpBody", [{:bytes, "hello"}, u64.(1)], nil},
      {"httpLastChunk", [], nil},
      # Bounded builders, tested up to the 20-digit U64 maximum at their reported bounds.
      {"httpCode", [u64.(200)], 210},
      {"httpCode", [u64.(404)], 210},
      {"httpCode", [u64.(0)], 210},
      {"httpCode", [u64.(418)], 210},
      {"httpCode", [u64.(max_u64)], 210},
      {"httpCL", [empty], 248},
      {"httpCL", [{:bytes, "hello"}], 248},
      {"httpDeclared", [u64.(0)], 248},
      {"httpDeclared", [u64.(12345)], 248},
      {"httpDeclared", [u64.(max_u64)], 248},
      # Direct-stream and composed response builders.
      {"httpDate", [date], 64},
      {"httpLine", [u64.(200), {:bytes, "OK"}], 64},
      {"httpLine", [u64.(418), {:bytes, "I'm a teapot"}], 256},
      {"httpJoin",
       [
         {:bytes, "HTTP/1.1 200 OK\r\n"},
         {:bytes, "Date: d\r\n"},
         {:bytes, "Connection: close\r\n"},
         {:bytes, "Content-Length: 2\r\n"},
         empty,
         {:bytes, "hi"}
       ], 128},
      {"httpRender", [u64.(200), {:bytes, "OK"}, date, ct, empty, u64.(0), u64.(0)], 512},
      {"httpRender", [u64.(200), {:bytes, "OK"}, date, empty, empty, u64.(1), u64.(0)], 512},
      {"httpRender", [u64.(204), {:bytes, "No Content"}, date, empty, empty, u64.(0), u64.(0)],
       512},
      {"httpRender",
       [u64.(200), {:bytes, "OK"}, date, ct, {:bytes, "hello world"}, u64.(0), u64.(0)], 512},
      {"httpRender",
       [u64.(200), {:bytes, "OK"}, date, empty, {:bytes, "hello world"}, u64.(0), u64.(1)], 512},
      {"httpRender",
       [u64.(418), {:bytes, "Teapot"}, date, empty, {:bytes, "tea"}, u64.(1), u64.(0)], 512},
      {"httpHead", [u64.(200), {:bytes, "OK"}, date, empty, u64.(0), u64.(0)], 512},
      {"httpHead", [u64.(200), {:bytes, "OK"}, date, ct, u64.(98765), u64.(1)], 512},
      {"httpChunked", [u64.(200), {:bytes, "OK"}, date, empty, u64.(0)], 512},
      {"httpDelim", [u64.(200), {:bytes, "OK"}, date, empty], 512},
      {"httpChunk", [empty], 64},
      {"httpChunk", [{:bytes, "hi"}], 64},
      {"httpChunk", [{:bytes, "0123456789abcdef"}], 128},
      {"httpMalformed", [date], 256},
      {"httpInternal", [date], 256},
      {"httpNotImplemented", [date], 256},
      {"httpTooLarge", [date], 256},
      {"httpExpect", [date], 256},
      {"httpContinue", [date], 128}
    ]

    agree_bcat!(dir, "render", funs, reps, cases)

    # Verify reported bound for httpCode(max_u64) is tight (210 succeeds, 209 traps).
    for mode <- [:alloc, :slots] do
      lower!(dir, "render", mode)
      assert run_trap!(dir, "render", call_http_code_max(210)) == "OK\n", "#{mode} bound 210"
      assert run_trap!(dir, "render", call_http_code_max(209)) == "TRAP\n", "#{mode} bound 209"
    end
  end

  test "static buffer bounds cover literals, bounded views, let-bound lengths, calls, and scratch" do
    dir = tmp_dir()
    path = Path.join(dir, "bounds.muro")

    File.write!(path, """
    def litOnly : run Bytes := b"abc"

    def oneByte : run Bytes := bytesCat b"a" b""

    def emptyCat : run Bytes := bytesCat b"" b""

    def boundedSub : run Π (+ o : U64) → Slice :=
      λ (+ o : U64) →
        slice (bytesCat b"abc" b"def") o (toU64 4)

    def cappedSub : run Π (+ o : U64) → Slice :=
      λ (+ o : U64) →
        slice (bytesCat b"ab" b"cd") o (toU64 10)

    def letLenSub : run Π (+ o : U64) → Slice :=
      λ (+ o : U64) →
        (λ (+ n : U64) → slice (bytesCat b"abc" b"def") o n) (toU64 3)

    def boundedUntil : run Π (+ b : U8) → Slice :=
      λ (+ b : U8) →
        sliceUntil (bytesCat b"abc" b"def") b

    def boundedAfter : run Π (+ b : U8) → Slice :=
      λ (+ b : U8) →
        sliceAfter (bytesCat b"abc" b"def") b

    def foldBoundedView : run Π (+ s : Slice) → Π (+ o : U64) → Bytes :=
      λ (+ s : Slice) → λ (+ o : U64) →
        sliceFold Bytes b"" (λ (_b : U8) → λ (_r : Slice) → λ (acc : Bytes) → bytesCat acc b"x")
          (slice s o (toU64 3))

    def wrap : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat (bytesCat b"[" s) b"]"

    def wrapLit : run Bytes := wrap b"ok"

    def dupScratch : run Bytes :=
      (λ (+ x : Bytes) → bytesCat x x) (bytesCat b"ab" b"cd")

    def openCat : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat b"p:" s
    """)

    {stdout, stderr} =
      capture_both(fn ->
        Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"])
      end)

    s_path = Path.join(dir, "bounds.s")
    assert stdout == s_path <> "\n"

    expected_notes = [
      "asm: buffer oneByte: at most 1 byte",
      "asm: buffer emptyCat: at most 0 bytes",
      "asm: buffer boundedSub: at most 6 bytes (output at most 4 bytes)",
      "asm: buffer cappedSub: at most 4 bytes",
      "asm: buffer letLenSub: at most 6 bytes (output at most 3 bytes)",
      "asm: buffer boundedUntil: at most 6 bytes",
      "asm: buffer boundedAfter: at most 6 bytes (output at most 5 bytes)",
      "asm: buffer foldBoundedView: at most 6 bytes (output at most 3 bytes)",
      "asm: buffer wrapLit: at most 4 bytes",
      "asm: buffer dupScratch: at most 12 bytes (output at most 8 bytes)"
    ]

    assert stderr == Enum.join(expected_notes, "\n") <> "\n"

    # CLI returns identical stdout and stderr.
    assert {:ok, ^stdout, ^stderr} = Muro.CLI.Emit.run([path, "--backend", "asm"])

    for mode <- [:alloc, :slots] do
      source = lower!(dir, "bounds", mode)
      assert Muro.Emit.Asm.buffer_notes(source) == expected_notes
      refute source =~ "@ buffer litOnly:"
      refute source =~ "@ buffer wrap:"
      refute source =~ "@ buffer openCat:"
    end
  end

  test "exported non-Bytes runs that reach bytesCat are refused, and skip/prefix work" do
    dir = tmp_dir()

    # Direct non-Bytes exported runs (U64, WBool, struct) are refused.
    for {name, body} <- [
          {"u64_cat", "def u64_cat : run U64 := bytesLen (bytesCat b\"a\" b\"b\")"},
          {"bool_cat", "def bool_cat : run WBool := sliceEq b\"ab\" (bytesCat b\"a\" b\"b\")"},
          {"struct_cat",
           """
           data Wrap : Type where
             w : Π (+ b : Bytes) → Wrap

           def struct_cat : run Wrap := w (bytesCat b"a" b"b")
           """},
          {"via_builder",
           """
           def parts : run Bytes := bytesCat b"a" b"b"
           def via_builder : run U64 := bytesLen parts
           """},
          {"via_internal",
           """
           def inner : run internal U64 := bytesLen (bytesCat b"a" b"b")
           def via_internal : run U64 := inner
           """}
        ] do
      book = book!(body)
      want = {:error, "asm:scope: run #{name}: bytesCat requires a Bytes or Slice result"}

      for mode <- [:alloc, :slots] do
        assert Muro.Emit.Asm.render(book, name, lowering: mode) == want
        assert Muro.Emit.Asm.render(book, name, lowering: mode, explain: true) == want
      end
    end

    # --asm-skip-unsupported keeps Bytes builders and skips non-Bytes bcat runs.
    bytes_path = Path.join(dir, "bytes_copy.muro")
    File.cp!("examples/bytes.muro", bytes_path)

    {stdout, stderr} =
      capture_both(fn ->
        Mix.Tasks.Muro.Emit.run([bytes_path, "--backend", "asm", "--asm-skip-unsupported"])
      end)

    s_path = Path.join(dir, "bytes_copy.s")
    assert stdout == s_path <> "\n"

    assert stderr =~
             "asm: skipped n_cat: asm:scope: run n_cat: bytesCat requires a Bytes or Slice result"

    assert stderr =~
             "asm: skipped yes_slice: asm:scope: run yes_slice: bytesCat requires a Bytes or Slice result"

    assert stderr =~ "asm: buffer parts: at most 5 bytes"
    source = File.read!(s_path)
    assert source =~ ".global parts\n"
    assert source =~ "@ buffer parts: at most 5 bytes\n"
    refute source =~ ~r/(?m)^n_cat:$/
    assemble!(dir, "bytes_copy.s")
  end

  test "two prefixed byte-concatenation books assemble, link, and run together on QEMU" do
    dir = tmp_dir()
    a_path = Path.join(dir, "a.muro")
    b_path = Path.join(dir, "b.muro")

    File.write!(a_path, """
    def join : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat b"A:" s

    def wrap : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat (join s) b"!"
    """)

    File.write!(b_path, """
    def join : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat b"B:" s

    def wrap : run Π (+ s : Bytes) → Bytes :=
      λ (+ s : Bytes) → bytesCat (join s) b"?"
    """)

    capture_both(fn ->
      Mix.Tasks.Muro.Emit.run([a_path, "--backend", "asm", "--asm-prefix", "a_"])
      Mix.Tasks.Muro.Emit.run([b_path, "--backend", "asm", "--asm-prefix", "b_"])
    end)

    a_src = File.read!(Path.join(dir, "a.s"))
    b_src = File.read!(Path.join(dir, "b.s"))
    assert a_src =~ "a_muro_bytes_put:"
    assert a_src =~ "a_muro_buf_join:"
    assert b_src =~ "b_muro_bytes_put:"
    assert b_src =~ "b_muro_buf_join:"
    refute a_src =~ ~r/(?m)^muro_bytes_put:$/
    refute b_src =~ ~r/(?m)^muro_bytes_put:$/

    main = """
      push {r4, r5, lr}
      ldr r0, =outbuf
      movs r1, #64
      ldr r2, =in_s
      movs r3, #2
      bl a_wrap
      bl print_slice
      ldr r0, =outbuf
      movs r1, #64
      ldr r2, =in_s
      movs r3, #2
      bl b_wrap
      bl print_slice
      pop {r4, r5, pc}
    """

    data = "in_s:\n  .byte 104, 105\n"
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), bcat_harness(main, data))
    assemble!(dir, "harness.s")
    assemble!(dir, "a.s")
    assemble!(dir, "b.s")
    link_objs!(dir, ["harness.o", "a.o", "b.o"])
    {out, status} = qemu!(dir)
    assert status == 0, out
    assert out == expected_slice("A:hi!") <> expected_slice("B:hi?")
  end

  # -- differential QEMU harness -----------------------------------------

  defp agree_bcat!(dir, stem, funs, reps, cases) do
    expected = ir_text(funs, reps, cases)

    for mode <- [:alloc, :slots] do
      lower!(dir, stem, mode)
      got = bcat_out(dir, stem, funs, reps, cases)

      if got != expected do
        bad =
          [cases, String.split(got, "\n"), String.split(expected, "\n")]
          |> Enum.zip()
          |> Enum.with_index()
          |> Enum.reject(fn {{_c, g, w}, _i} -> g == w end)
          |> Enum.take(5)
          |> Enum.map_join("\n", fn {{c, g, w}, i} ->
            "#{mode} case #{i} #{inspect(c, limit: 8)}\n  qemu #{g}\n  ir   #{w}"
          end)

        flunk(bad)
      end
    end
  end

  defp ir_text(funs, _reps, cases) do
    Enum.map_join(cases, "", fn {f, args, _cap} ->
      vals =
        Enum.map(args, fn
          {:ram, b} -> {:bytes, b}
          v -> v
        end)

      {:bytes, bin} = ok!(Muro.IR.Eval.call(funs, f, vals))
      expected_slice(bin)
    end)
  end

  defp expected_slice(bin) do
    hex32(byte_size(bin)) <>
      Enum.map_join(:binary.bin_to_list(bin), "", &hex8/1) <> "\n"
  end

  defp bcat_out(dir, stem, funs, reps, cases) do
    sigs =
      Map.new(funs, &{&1.name, {Enum.map(&1.params, fn p -> Muro.IR.param_lay(p) end), &1.ret}})

    {chunks, {_i, data}} =
      Enum.map_reduce(cases, {0, []}, fn {f, args, cap}, {i, data} ->
        {lays, ret} = Map.fetch!(sigs, f)
        {code, data} = case_asm(f, args, cap, lays, ret, reps, i, data)
        {code, {i + 1, data}}
      end)

    main =
      "  push {r4, r5, r6, r7, lr}\n" <>
        "  sub sp, #124\n" <>
        Enum.join(chunks) <>
        "  add sp, #124\n" <>
        "  pop {r4, r5, r6, r7, pc}\n"

    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), bcat_harness(main, Enum.join(Enum.reverse(data))))
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    link_objs!(dir, ["harness.o", "#{stem}.o"])
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
  end

  defp case_asm(f, args, cap, lays, :slice, reps, i, data) do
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

    ncrn0 = if cap == nil, do: 0, else: 2
    locs = test_aapcs(lays, ncrn0, reps)

    {stack, regs} =
      Enum.zip(locs, words)
      |> Enum.flat_map(fn {ls, ws} -> Enum.zip(ls, ws) end)
      |> Enum.split_with(&match?({{:stack, _}, _}, &1))

    put = fn
      r, {:label, lab} -> "  ldr #{r}, =#{lab}"
      r, n -> "  ldr #{r}, =#{n}"
    end

    buf_load =
      if cap == nil do
        []
      else
        ["  ldr r0, =outbuf", "  ldr r1, =#{cap}"]
      end

    code =
      ["  @ case #{i}: #{f}"] ++
        copy ++
        Enum.flat_map(stack, fn {{:stack, off}, w} ->
          [put.("r0", w), "  str r0, [sp, ##{off}]"]
        end) ++
        Enum.map(regs, fn {{:reg, r}, w} -> put.("r#{r}", w) end) ++
        buf_load ++
        ["  bl #{f}", "  bl print_slice", "  b 7f", "  .ltorg", "7:"]

    {Enum.join(code, "\n") <> "\n", data}
  end

  # -- trap call fragments ------------------------------------------------

  defp call_parts(cap) do
    """
      ldr r0, =outbuf
      ldr r1, =#{cap}
      bl parts
    """
  end

  defp call_empty_both(cap) do
    """
      ldr r0, =outbuf
      ldr r1, =#{cap}
      bl emptyBoth
    """
  end

  defp call_nested(cap) do
    """
      ldr r0, =s_k
      str r0, [sp, #0]
      movs r0, #1
      str r0, [sp, #4]
      ldr r0, =s_v
      str r0, [sp, #8]
      movs r0, #1
      str r0, [sp, #12]
      ldr r0, =outbuf
      ldr r1, =#{cap}
      ldr r2, =s_w
      movs r3, #1
      bl nested
    """
  end

  defp call_branch(flag, cap) do
    """
      ldr r0, =outbuf
      ldr r1, =#{cap}
      movs r2, ##{flag}
      ldr r3, =s_k
      movs r4, #1
      str r4, [sp, #0]
      bl branchLit
    """
  end

  defp call_let_reuse(cap) do
    """
      ldr r0, =s_k
      str r0, [sp, #0]
      movs r0, #1
      str r0, [sp, #4]
      ldr r0, =outbuf
      ldr r1, =#{cap}
      ldr r2, =s_ab
      movs r3, #2
      bl letReuse
    """
  end

  defp call_rep(n, cap) do
    """
      ldr r0, =s_ab
      str r0, [sp, #0]
      movs r0, #2
      str r0, [sp, #4]
      ldr r0, =outbuf
      ldr r1, =#{cap}
      movs r2, ##{n}
      movs r3, #0
      bl rep
    """
  end

  defp call_fold_build(cap) do
    """
      ldr r0, =outbuf
      ldr r1, =#{cap}
      ldr r2, =s_4
      movs r3, #4
      bl foldBuild
    """
  end

  defp call_http_code_max(cap) do
    """
      ldr r0, =outbuf
      ldr r1, =#{cap}
      ldr r2, =0xFFFFFFFF
      ldr r3, =0xFFFFFFFF
      bl httpCode
    """
  end

  defp run_trap!(dir, stem, call) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), trap_harness(call))
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    link_objs!(dir, ["harness.o", "#{stem}.o"])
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
      push {r4, lr}
      sub sp, #32
    #{call}
      add sp, #32
      movs r0, #4
      ldr r1, =ok_msg
      bkpt #0xAB
      pop {r4, pc}
      .ltorg

    .section .rodata
    .align 2
    trap_msg:
      .asciz "TRAP\\n"
    ok_msg:
      .asciz "OK\\n"
    s_k:
      .byte 107
    s_v:
      .byte 118
    s_w:
      .byte 119
    s_ab:
      .byte 97, 98
    s_4:
      .byte 49, 50, 51, 52

    .section .bss
    .align 2
    outbuf:
      .space 512
    """
  end

  defp bcat_harness(main, data) do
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
    .type print_slice, %function
    .thumb_func
    print_slice:
      push {r4, r5, lr}
      movs r4, r0
      movs r5, r1
      movs r0, r1
      bl put_hex32
    .Lps_loop:
      cmp r5, #0
      beq .Lps_done
      ldrb r0, [r4]
      bl put_hex8
      adds r4, #1
      subs r5, #1
      b .Lps_loop
    .Lps_done:
      bl put_nl
      pop {r4, r5, pc}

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
    .type put_hex8, %function
    .thumb_func
    put_hex8:
      push {r4, lr}
      movs r4, r0
      lsrs r0, r4, #4
      movs r1, #15
      ands r0, r1
      cmp r0, #10
      blo .Lh8a
      adds r0, #39
    .Lh8a:
      adds r0, #48
      bl put_char
      movs r0, r4
      movs r1, #15
      ands r0, r1
      cmp r0, #10
      blo .Lh8b
      adds r0, #39
    .Lh8b:
      adds r0, #48
      bl put_char
      pop {r4, pc}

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

    .section .rodata
    #{data}
    .section .bss
    .align 2
    cursor:
      .space 4
    rambuf:
      .space 64
    outbuf:
      .space 1024
    line:
      .space 2048
    """
  end

  # -- shared helpers -----------------------------------------------------

  defp assert_zero_heap_bcat(dir, stem, source) do
    for word <- ~w(arena muro_suc muro_zero_obj muro_reset svc) do
      refute source =~ word, "#{stem}.s mentions #{word}"
    end

    assemble!(dir, "#{stem}.s")

    {out, 0} =
      System.cmd(tool!("arm-none-eabi-nm"), ["-u", "#{stem}.o"], cd: dir, stderr_to_stdout: true)

    assert out == "", "undefined symbols in #{stem}.o:\n#{out}"
  end

  defp encode({:word, k, n}, _lay, _reps) when k in [:u64, :i64],
    do: [n &&& 0xFFFFFFFF, n >>> 32]

  defp encode({:nat, n}, :nat, _reps) when is_integer(n) and n >= 0,
    do: [n &&& 0xFFFFFFFF, n >>> 32]

  defp encode({:word, _k, n}, _lay, _reps), do: [n]
  defp encode(true, _lay, _reps), do: [1]
  defp encode(false, _lay, _reps), do: [0]

  defp shape(lay, _reps) when lay in [:u8, :u32, :wbool], do: {1, 4, :r1}
  defp shape(k, _reps) when k in [:u64, :i64, :nat], do: {2, 8, :r2}
  defp shape(:slice, _reps), do: {2, 4, :r2}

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

  defp bytes_list(""), do: "0"
  defp bytes_list(b), do: b |> :binary.bin_to_list() |> Enum.join(", ")

  defp hex32(n), do: n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(8, "0")
  defp hex8(n), do: n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(2, "0")

  defp lower!(dir, stem, mode) do
    path = Path.join(dir, "#{stem}.muro")
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, source} = Muro.Emit.Asm.render(book, stem, lowering: mode)
    File.write!(Path.join(dir, "#{stem}.s"), source)
    source
  end

  defp image!(path) do
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, refuse_f32: true)
    {funs, Muro.IR.Rep.of_book(book)}
  end

  defp book!(src) do
    dir = tmp_dir()
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    {:ok, book} = Muro.Load.file(path, [])
    book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
  end

  defp ok!({:ok, v}), do: v
  defp ok!(other), do: flunk("IR.Eval failed: #{inspect(other)}")

  defp capture_both(fun) do
    parent = self()

    err =
      capture_io(:stderr, fn ->
        send(parent, {:stdout, capture_io(fun)})
      end)

    assert_received {:stdout, out}
    {out, err}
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
    path = System.find_executable(name)
    assert is_binary(path) and File.regular?(path), "#{name} not found"
    path
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_bcat_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
