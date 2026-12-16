defmodule Muro.EmitAsmSkipPrefixTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @half_ok_sha "5f68605bf2686a6a1928fc5ebab210e38608cf09c069d8c8448edb9cbeb26f23"

  @has """
  def has : run Π (n : U8) → U8 :=
    λ (n : U8) → addi n (toU8 1)
  """

  @mixed """
  def has : run Π (n : U8) → U8 :=
    λ (n : U8) → addi n (toU8 1)

  def wrap : run Unit :=
    tt
  """

  test "a book inside the fragment is unchanged when the new options are absent" do
    book = load!("examples/half_ok.muro")
    {:ok, plain} = Muro.Emit.Asm.render(book, "half_ok")
    {:ok, listed} = Muro.Emit.Asm.render(book, "half_ok", [])
    {skipped, err} = render_io(book, "half_ok", skip_unsupported: true)

    {:ok, nil_prefix} =
      Muro.Emit.Asm.render(book, "half_ok", prefix: nil, skip_unsupported: false)

    assert plain == listed
    assert {:ok, plain} == skipped
    assert plain == nil_prefix
    assert err == ""
    assert byte_size(plain) == 2071

    assert :crypto.hash(:sha256, plain) |> Base.encode16(case: :lower) == @half_ok_sha
    refute plain =~ "@ skipped:"
  end

  test "the strict default still refuses a Unit run, and the flag skips it" do
    book = book!(@mixed)

    assert Muro.Emit.Asm.render(book, "mixed") ==
             {:error, "asm:scope: run wrap: result has layout Unit"}

    {only, _} = render_io(book!(@has), "has", skip_unsupported: true)
    {:ok, only} = only
    refute only =~ "@ skipped:"

    {{:ok, source}, err} = render_io(book, "mixed", skip_unsupported: true)
    assert err == "asm: skipped wrap: asm:scope: run wrap: result has layout Unit\n"
    assert source =~ "@ skipped: wrap: asm:scope: run wrap: result has layout Unit\n"
    assert source =~ ".global has\n"
    refute source =~ ~r/(?m)^wrap:$/
    refute source =~ "muro_suc:"
    assert fun_text(source, "has") == fun_text(only, "has")

    {{:ok, slots}, slots_err} =
      render_io(book, "mixed", skip_unsupported: true, lowering: :slots)

    assert slots_err == "asm: skipped wrap: asm:scope: run wrap: result has layout Unit\n"
    assert slots =~ ".global has\n"
    assert slots =~ "@ skipped: wrap: asm:scope: run wrap: result has layout Unit\n"
    refute slots =~ "muro_suc:"
  end

  test "a Nat run beside a word run stays on the protocol image" do
    book =
      book!("""
      def has : run Π (n : U8) → U8 :=
        λ (n : U8) → addi n (toU8 1)

      def tick : run Π (n : Nat) → Nat :=
        λ (n : Nat) → suc n
      """)

    for mode <- [:alloc, :slots] do
      assert {:ok, source} = Muro.Emit.Asm.render(book, "nat", lowering: mode)
      assert source =~ ".global has\n"
      assert source =~ ".global tick\n"
      assert source =~ "muro_trap"
      refute source =~ "muro_suc:"
      refute source =~ "arena"
    end

    {{:ok, source}, err} = render_io(book, "nat", skip_unsupported: true)
    assert err == ""
    assert source =~ ".global tick\n"
    refute source =~ "@ skipped:"
  end

  test "a caller of a skipped run is refused, and a book of only skipped runs is refused" do
    caller =
      book!("""
      def cat : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
        λ (+ a : Bytes) → λ (+ b : Bytes) → bytesLen (bytesCat a b)

      def use : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
        λ (+ a : Bytes) → λ (+ b : Bytes) → cat a b

      def has : run Π (n : U8) → U8 :=
        λ (n : U8) → addi n (toU8 1)
      """)

    {{:error, message}, err} = render_io(caller, "caller", skip_unsupported: true)

    assert message ==
             "asm: use uses cat, skipped: asm:scope: run cat: bytesCat requires a Bytes or Slice result"

    assert err == ""

    lambda =
      book!("""
      def bad : run Π (f : Π (x : Nat) → Nat) → Nat :=
        λ (f : Π (x : Nat) → Nat) → f 0
      """)

    assert Muro.Emit.Asm.render(lambda, "lam", skip_unsupported: true) ==
             {:error, "asm: nothing to emit"}

    string = book!("def s : run String := \"hi\"\n")

    assert Muro.Emit.Asm.render(string, "s", skip_unsupported: true) ==
             {:error, "asm: nothing to emit"}

    may_fail = load!("examples/may-fail-free.muro")

    assert Muro.Emit.Asm.render(may_fail, "may_fail") ==
             Muro.Emit.Asm.render(may_fail, "may_fail", skip_unsupported: true)

    assert {:error, "c:mayfail\n" <> _} =
             Muro.Emit.Asm.render(may_fail, "may_fail", skip_unsupported: true)
  end

  test "a higher-order run is skipped and a Nat run beside it stays on the Nat image" do
    book =
      book!("""
      def id : run Π (n : Nat) → Nat :=
        λ (n : Nat) → n

      def bad : run Π (f : Π (x : Nat) → Nat) → Nat :=
        λ (f : Π (x : Nat) → Nat) → f 0

      def go : run Nat := bad id
      """)

    {{:ok, source}, err} = render_io(book, "ho", skip_unsupported: true)

    assert err ==
             "asm: skipped bad: c:lambda: run bad\nasm: skipped go: c:lambda: run go\n"

    assert source =~
             "@ skipped: bad: c:lambda: run bad\n@ skipped: go: c:lambda: run go\n"

    assert source =~ "\nid:\n"
    assert source =~ "muro_suc:"
    refute source =~ ~r/(?m)^bad:$/
    refute source =~ ~r/(?m)^go:$/
  end

  test "a string does not flip a Nat book, and its fold step is not emitted" do
    book =
      book!("""
      def n : run Nat := suc 0

      def junk : run String :=
        let (h, t) = (sliceFold U8 (toU8 0) (λ (b : U8) → λ (_r : Slice) → λ (a : U8) → addi a b) (b"ab"), "z") in
        t
      """)

    {{:ok, source}, err} = render_io(book, "nf", skip_unsupported: true)
    assert err =~ "asm: skipped junk:"
    assert source =~ "muro_suc:"
    assert source =~ "\nn:\n"
    assert source =~ "@ skipped: junk:"
    refute source =~ ~r/(?m)^step[0-9]*:$/
    refute source =~ ~r/(?m)^muro_fold_step/
  end

  test "a session that calls a skipped run refuses the book" do
    book =
      book!("""
      data Frame : Type where
        bytes : Π (p : Nat × Nat) → Frame
        headers : Frame

      data Bool : Type where
        true : Bool
        false : Bool

      def has : run Π (n : U8) → U8 :=
        λ (n : U8) → addi n (toU8 1)

      def late : run Π (+ f : Frame) → Bool :=
        λ (+ f : Frame) →
          match f motive (λ _ → Bool)
            | bytes _ => true
            | headers => false

      session s :=
        recv (f : Frame) (case (late f)
          | true => send Nat end
          | false => end)
      """)

    {{:error, message}, err} = render_io(book, "sess", skip_unsupported: true)

    assert message ==
             "asm: s uses late, skipped: asm:scope: run late: parameter f type Frame has 2 constructors"

    assert err == ""
  end

  test "a prefix is rejected unless it is an identifier, and every defined label takes it" do
    book = book!(@mixed)

    assert Muro.Emit.Asm.render(book, "p", prefix: "1bad") ==
             {:error, "asm: prefix must match ^[A-Za-z_][A-Za-z0-9_]*$, got \"1bad\""}

    assert Muro.Emit.Asm.render(book, "p", prefix: "") ==
             {:error, Muro.Emit.Asm.prefix_message("")}

    assert Muro.Emit.Asm.render(book, "p", prefix: "ws-frame") ==
             {:error, Muro.Emit.Asm.prefix_message("ws-frame")}

    {{:ok, source}, _} = render_io(book, "p", skip_unsupported: true, prefix: "http_")
    labels = defined_labels(source)
    assert labels != []

    assert Enum.all?(
             labels,
             &(String.starts_with?(&1, "http_") or String.starts_with?(&1, ".Lhttp_"))
           )

    assert "http_has" in labels
    refute "has" in labels
    refute "http_wrap" in labels
    assert source =~ "@ skipped: wrap: asm:scope: run wrap: result has layout Unit"
    assert source =~ ".global http_has\n"
    assert bare(source, ["has", "wrap", "muro_suc"]) == []

    half = load!("examples/half_ok.muro")
    {:ok, plain} = Muro.Emit.Asm.render(half, "half_ok")
    {:ok, prefixed} = Muro.Emit.Asm.render(half, "half_ok", prefix: "nat_")
    old = defined_labels(plain)
    assert Enum.sort(defined_labels(prefixed)) == Enum.sort(Enum.map(old, &renamed("nat_", &1)))
    assert Enum.any?(old, &String.starts_with?(&1, ".L"))
    assert bare(prefixed, old) == []
  end

  test "a local label stays local under a prefix" do
    half = load!("examples/half_ok.muro")
    {:ok, plain} = Muro.Emit.Asm.render(half, "half_ok")
    {:ok, prefixed} = Muro.Emit.Asm.render(half, "half_ok", prefix: "nat_")
    locals = Enum.filter(defined_labels(plain), &String.starts_with?(&1, ".L"))
    assert locals != []

    for name <- locals do
      assert prefixed =~ "\n.Lnat_" <> String.trim_leading(name, ".L") <> ":"
      refute prefixed =~ "nat_" <> name
    end
  end

  test "an instruction mnemonic is never renamed, even when a run has its name" do
    book =
      book!("""
      def adds : run Π (+ x : U64) → U64 :=
        λ (+ x : U64) → x

      def twice : run Π (+ x : U64) → U64 :=
        λ (+ x : U64) → adds (adds x)
      """)

    {:ok, plain} = Muro.Emit.Asm.render(book, "mn")
    {:ok, prefixed} = Muro.Emit.Asm.render(book, "mn", prefix: "p_")
    assert prefixed =~ "\np_adds:"
    assert prefixed =~ "bl p_adds"
    mnemonics = fn src -> Regex.scan(~r/^\s+adds\s/m, src) |> length() end
    assert mnemonics.(prefixed) == mnemonics.(plain)
  end

  test "a byte literal keeps its shared weak comdat name under a prefix" do
    book =
      book!("""
      def eq : run Π (+ s : Slice) → WBool :=
        λ (+ s : Slice) → sliceEq s b"GET "
      """)

    {:ok, plain} = Muro.Emit.Asm.render(book, "bytes")
    {:ok, prefixed} = Muro.Emit.Asm.render(book, "bytes", prefix: "ws_")
    [lit] = Regex.run(~r/muro_b_[0-9a-f]{64}/, plain)
    full = :crypto.hash(:sha256, "GET ") |> Base.encode16(case: :lower)
    assert lit == "muro_b_" <> full
    assert prefixed =~ ".section .rodata.#{lit},\"aG\",%progbits,#{lit},comdat"
    assert prefixed =~ ".weak #{lit}\n"
    refute prefixed =~ "ws_muro_b_"
    assert prefixed =~ "\nws_eq:"
    assert bare(prefixed, defined_labels(plain) -- [lit]) == []
  end

  test "the weak COMDAT symbols are muro_b_<sha256> and muro_empty_bytes, and a prefix leaves them" do
    books = [
      book!("""
      def eq : run Π (+ s : Slice) → WBool :=
        λ (+ s : Slice) → sliceEq s b"GET "

      def eq2 : run Π (+ s : Slice) → WBool :=
        λ (+ s : Slice) → sliceEq s b"POST"
      """),
      book!("""
      def until : run Π (+ s : Slice) → Slice :=
        λ (+ s : Slice) → sliceUntil s (toU8 58)

      def after : run Π (+ s : Slice) → Slice :=
        λ (+ s : Slice) → sliceAfter s (toU8 58)
      """),
      load!("test/fixtures/asm_words.muro")
    ]

    exempt = ~r/^(muro_b_[0-9a-f]{64}|muro_empty_bytes)$/
    weak = fn src -> Regex.scan(~r/^\.weak (\S+)$/m, src) |> Enum.map(&List.last/1) end

    for {book, i} <- Enum.with_index(books), lowering <- [:alloc, :slots] do
      stem = "weak#{i}"
      {:ok, plain} = Muro.Emit.Asm.render(book, stem, lowering: lowering)
      {:ok, prefixed} = Muro.Emit.Asm.render(book, stem, lowering: lowering, prefix: "q_")
      assert weak.(plain) == weak.(prefixed)
      assert Enum.all?(weak.(plain), &Regex.match?(exempt, &1))
      refute prefixed =~ "q_muro_b_"
      refute prefixed =~ "q_muro_empty_bytes"
    end

    {:ok, src} =
      Muro.Emit.Asm.render(
        book!("""
        def after : run Π (+ s : Slice) → Slice :=
          λ (+ s : Slice) → sliceAfter s (toU8 58)
        """),
        "empty",
        prefix: "q_"
      )

    assert src =~ ".weak muro_empty_bytes\n"
    assert src =~ ".section .rodata.muro_empty_bytes,\"aG\",%progbits,muro_empty_bytes,comdat"
    assert src =~ "ldr r0, =muro_empty_bytes\n"
    assert src =~ "\nmuro_empty_bytes:\n"
  end

  test "a quoted string in a symbol operand is not renamed" do
    src = """
    has:
      .word "has"
      .word "has", has
      .word "has\\"has", has
      .long tab-.
      ldr r0, ="has"
      ldr r1, =has
    tab:
      bx lr
    """

    out = Muro.Emit.Asm.prefix_source(src, "p_")
    lines = String.split(out, "\n")

    assert "  .word \"has\"" in lines
    assert "  .word \"has\", p_has" in lines
    assert "  .word \"has\\\"has\", p_has" in lines
    assert "  ldr r0, =\"has\"" in lines
    assert "  ldr r1, =p_has" in lines
    refute out =~ "\"p_has\""
    assert src == Muro.Emit.Asm.prefix_source(src, nil)
  end

  test "a symbol is renamed only where a symbol can stand" do
    src = """
    @ a comment that names has: and unified
    .syntax unified
    .cpu cortex-m0
    .thumb
    .text
    .global has, unified
    .type has, %function
    .thumb_func
    has:
      ldr r0, =unified+4
      ldr r1, unified
      adr r2, has
      adds r0, #1
      bl unified
      beq has
      b.n has @ trailing has
    unified:
      bx lr
    .size has, .-has
    .align 2
    tab:
      .word has, unified+1
      .long tab-.
    .size tab, 8
    .section .text.has,"ax",%progbits
    .section .rodata.tab,"aG",%progbits,tab,comdat
    .byte 1
    """

    out = Muro.Emit.Asm.prefix_source(src, "p_")

    expect = [
      "@ a comment that names has: and unified",
      ".syntax unified",
      ".cpu cortex-m0",
      ".global p_has, p_unified",
      ".type p_has, %function",
      "p_has:",
      "  ldr r0, =p_unified+4",
      "  ldr r1, p_unified",
      "  adr r2, p_has",
      "  adds r0, #1",
      "  bl p_unified",
      "  beq p_has",
      "  b.n p_has @ trailing has",
      "p_unified:",
      ".size p_has, .-p_has",
      "p_tab:",
      "  .word p_has, p_unified+1",
      "  .long p_tab-.",
      ".size p_tab, 8",
      ".section .text.p_has,\"ax\",%progbits",
      ".section .rodata.p_tab,\"aG\",%progbits,p_tab,comdat"
    ]

    lines = String.split(out, "\n")
    for line <- expect, do: assert(line in lines, "missing #{inspect(line)} in\n#{out}")
    assert src == Muro.Emit.Asm.prefix_source(src, nil)
  end

  test "a session layout base takes the prefix" do
    book =
      book!("""
      data Frame : Type where
        bytes : Frame
        headers : Frame

      def muro_sess_s_init : run Frame := bytes

      session s := recv (f : Frame) (case f
        | bytes => send Nat end
        | headers => end)
      """)

    {:ok, {plain, omitted}} = Muro.Emit.Asm.session_layout(book, "clash")

    {:ok, {prefixed, prefixed_omitted}} =
      Muro.Emit.Asm.session_layout(book, "clash", prefix: "ws_")

    assert omitted == prefixed_omitted
    assert plain != []
    assert Enum.map(prefixed, & &1.base) == Enum.map(plain, &("ws_" <> &1.base))

    {:ok, source} = Muro.Emit.Asm.render(book, "clash", prefix: "ws_")

    for row <- prefixed do
      assert source =~ row.base
    end

    assert bare(source, Enum.map(plain, & &1.base)) == []
  end

  test "the mix task prints the skip line, refuses a closure, and rejects a bad prefix" do
    dir = tmp_dir()
    path = Path.join(dir, "mixed.muro")
    File.write!(path, @mixed)

    assert_raise Mix.Error, ~r/asm:scope/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"])
    end

    refute File.exists?(Path.join(dir, "mixed.s"))

    {stdout, stderr} =
      capture_both(fn ->
        Mix.Tasks.Muro.Emit.run([
          path,
          "--backend",
          "asm",
          "--asm-skip-unsupported",
          "--asm-prefix",
          "ws_"
        ])
      end)

    s = Path.join(dir, "mixed.s")
    assert stdout =~ s
    assert stderr == "asm: skipped wrap: asm:scope: run wrap: result has layout Unit\n"
    source = File.read!(s)
    assert source =~ ".global ws_has\n"
    assert source =~ "@ skipped: wrap: asm:scope: run wrap: result has layout Unit"
    refute source =~ ~r/(?m)^wrap:$/

    {:ok, [written]} = Muro.emit_asm(path, skip_unsupported: true, prefix: "ws_")
    assert written == s
    assert File.read!(written) == source

    caller = Path.join(dir, "caller.muro")

    File.write!(caller, """
    def cat : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
      λ (+ a : Bytes) → λ (+ b : Bytes) → bytesLen (bytesCat a b)

    def use : run Π (+ a : Bytes) → Π (+ b : Bytes) → U64 :=
      λ (+ a : Bytes) → λ (+ b : Bytes) → cat a b
    """)

    assert_raise Mix.Error,
                 ~r/asm: use uses cat, skipped: asm:scope: run cat: bytesCat requires a Bytes or Slice result/,
                 fn ->
                   Mix.Tasks.Muro.Emit.run([caller, "--backend", "asm", "--asm-skip-unsupported"])
                 end

    refute File.exists?(Path.join(dir, "caller.s"))

    empty = Path.join(dir, "empty.muro")
    File.write!(empty, "def s : run String := \"hi\"\n")

    assert_raise Mix.Error, ~r/asm: nothing to emit/, fn ->
      Mix.Tasks.Muro.Emit.run([empty, "--backend", "asm", "--asm-skip-unsupported"])
    end

    refute File.exists?(Path.join(dir, "empty.s"))

    assert_raise Mix.Error, ~r/prefix must match/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "asm", "--asm-prefix", "1bad"])
    end

    assert_raise Mix.Error, ~r/--asm-skip-unsupported is only valid with --backend asm/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--asm-skip-unsupported"])
    end

    assert_raise Mix.Error, ~r/--asm-prefix is only valid with --backend asm/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "c", "--asm-prefix", "ws_"])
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

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_skip_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp render_io(book, stem, opts) do
    parent = self()

    err =
      capture_io(:stderr, fn ->
        send(parent, {:rendered, Muro.Emit.Asm.render(book, stem, opts)})
      end)

    assert_received {:rendered, result}
    {result, err}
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

  defp defined_labels(source) do
    source
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^([A-Za-z_.][A-Za-z0-9_.]*):$/, String.trim(line)) do
        [_, name] -> [name]
        _ -> []
      end
    end)
  end

  defp renamed(prefix, ".L" <> rest), do: ".L" <> prefix <> rest

  defp renamed(prefix, name) do
    if Regex.match?(~r/^muro_b_[0-9a-f]{64}$/, name), do: name, else: prefix <> name
  end

  # A defined name that still appears as its own token, or as the symbol
  # in `.section .rodata.<name>`. A prefixed occurrence is a different token.
  defp bare(source, names) do
    body =
      source
      |> String.split("\n")
      |> Enum.reject(&String.starts_with?(String.trim_leading(&1), "@"))
      |> Enum.join("\n")

    Enum.filter(names, fn name ->
      Regex.match?(~r/(?<![A-Za-z0-9_.])#{Regex.escape(name)}(?![A-Za-z0-9_])/, body) or
        Regex.match?(~r/(?<=\.rodata\.)#{Regex.escape(name)}(?![A-Za-z0-9_])/, body)
    end)
  end

  defp fun_text(source, name) do
    case Regex.run(~r/(?:^|\n)#{name}:\n(.*?)(?:\n\.size |\z)/s, source) do
      [_, body] -> body
      _ -> flunk("no function #{name}")
    end
  end
end
