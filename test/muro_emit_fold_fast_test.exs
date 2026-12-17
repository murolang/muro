defmodule Muro.EmitFoldFastTest do
  use ExUnit.Case, async: true

  @moduletag timeout: 120_000

  test "a border automaton becomes :binary.match and agrees with the byte loop" do
    src = emit!("crlf", crlf_book(), ProbeCrlfFast)
    body = fun_src(src, "crlfFold")
    assert body =~ ":binary.match(muro__s, muro_needle_pat_0())"
    assert src =~ "@on_load :muro_init_pats"
    assert src =~ ":binary.compile_pattern(<<13, 10, 13, 10>>)"
    refute body =~ "0xFFFFFFFFFFFFFFFF"
    refute body =~ "recur.("
    [{ProbeCrlfFast, _}] = Code.compile_string(src)

    samples = [
      "",
      "\r\n\r\n",
      "\r\n\r\n\r\n",
      "abc\r\n\r\nxyz",
      "\r\n\r\r\n\r\n",
      "\r\r\n\r\n",
      :binary.copy("a", 80) <> "\r\n\r\n" <> :binary.copy("b", 40),
      :binary.copy("a", 200),
      "\r\n\r",
      "\n\n",
      <<13, 10, 13, 13, 10, 13, 10>>,
      :binary.copy(<<13>>, 12),
      <<0, 255, 10, 13>>
    ]

    for bin <- samples do
      assert call(ProbeCrlfFast, :crlfFold, [bin]) == crlf_oracle(bin)
    end

    big = :binary.copy("a", 16_384)
    assert call(ProbeCrlfFast, :crlfFold, [big]) == crlf_oracle(big)
    assert reductions(fn -> call(ProbeCrlfFast, :crlfFold, [big]) end) < 1_000
  end

  test "a step that is the identity off one byte skips to that byte" do
    src = emit!("count", count_book(), ProbeCountFast)
    assert fun_src(src, "countLf") =~ ":binary.match"
    refute fun_src(src, "countLf") =~ "muro__r"
    [{ProbeCountFast, _}] = Code.compile_string(src)

    body = :binary.copy("a", 1000) <> "\n" <> :binary.copy("b", 1000) <> "\n\n"
    assert call(ProbeCountFast, :countLf, [body]) == 3
    assert call(ProbeCountFast, :countLf, [:binary.copy("a", 50)]) == 0
    assert call(ProbeCountFast, :countStop, [:binary.copy(<<10>>, 500)]) == 3

    assert reductions(fn -> call(ProbeCountFast, :countStop, [:binary.copy(<<10>>, 4_000)]) end) <
             1_000
  end

  test "a string step gated on one index stays a byte loop" do
    src = emit!("gated", gated_book(), ProbeGatedFast)
    refute src =~ ":binary.match"
    assert fun_src(src, "gatedFold") =~ "muro_fold_0("
    assert src =~ ~r/defp muro_fold_0\(\w+, <<\w+, \w+::binary>>/
    refute src =~ "recur.("
    [{ProbeGatedFast, _}] = Code.compile_string(src)

    for bin <- ["", "\n\n", "\n", "aaaaa\n\n", "xxxx\n\n", "\n\n\n\n\n\n\n", "aaaaa\naaaaa\n\n"] do
      assert call(ProbeGatedFast, :gatedFold, [bin]) == gated_oracle(bin)
    end
  end

  test "a stop whose binder is not the accumulator name still returns early" do
    book = named_book()
    src = emit!("named", book, ProbeNamedFast)
    body = fun_src(src, "countNamed")
    assert body =~ "== 1"
    assert body =~ "muro__off >= muro__n"
    [{ProbeNamedFast, _}] = Code.compile_string(src)

    bins = ["", "a", "\n\n", :binary.copy(<<10>>, 2), :binary.copy(<<10>>, 500)]
    assert_eval(ProbeNamedFast, :countNamed, book, "countNamed", bins)
    assert call(ProbeNamedFast, :countNamed, [:binary.copy(<<10>>, 500)]) == 3

    assert reductions(fn ->
             call(ProbeNamedFast, :countNamed, [:binary.copy(<<10>>, 4_000)])
           end) < 1_000
  end

  test "two hot octets compile in order and skip the rest" do
    book = hot_book(2)
    src = emit!("hot2", book, ProbeHot2Fast)
    body = fun_src(src, "countHot")
    assert body =~ "muro_hot_pat_0()"
    assert src =~ ":binary.compile_pattern([<<10>>, <<58>>])"
    [{ProbeHot2Fast, _}] = Code.compile_string(src)

    bins = ["", "a", ":", "\n", "\r", "a:b\n", "::\n", :binary.copy("a", 64)]
    assert_eval(ProbeHot2Fast, :countHot, book, "countHot", bins)
    assert call(ProbeHot2Fast, :countHot, ["a:b\n"]) == 2

    assert reductions(fn -> call(ProbeHot2Fast, :countHot, [:binary.copy("a", 4_000)]) end) <
             1_000
  end

  test "three hot octets compile in order and skip the rest" do
    book = hot_book(3)
    src = emit!("hot3", book, ProbeHot3Fast)
    body = fun_src(src, "countHot")
    assert body =~ "muro_hot_pat_0()"
    assert src =~ ":binary.compile_pattern([<<10>>, <<13>>, <<58>>])"
    [{ProbeHot3Fast, _}] = Code.compile_string(src)

    bins = ["", "\r", "\r\n", ":", "a:b\r\n", :binary.copy("a", 64)]
    assert_eval(ProbeHot3Fast, :countHot, book, "countHot", bins)
    assert call(ProbeHot3Fast, :countHot, ["a:b\r\n"]) == 3

    assert reductions(fn -> call(ProbeHot3Fast, :countHot, [:binary.copy("a", 4_000)]) end) <
             1_000
  end

  test "a hot step that reads the leftover slice binds it" do
    book = rest_book()
    src = emit!("rest", book, ProbeRestFast)
    body = fun_src(src, "sumRest")
    assert body =~ "muro__r = :binary.part"
    [{ProbeRestFast, _}] = Code.compile_string(src)

    bins = ["", "abc", "\n", "\nZ", "a\nb", "\n\n", "\nXY\nZ"]
    assert_eval(ProbeRestFast, :sumRest, book, "sumRest", bins)
    assert call(ProbeRestFast, :sumRest, ["\nXY\nZ"]) == 5
  end

  # `r__look` is not an Elixir function spelling, so the emitter prints
  # `muro__` plus its encoding. That spelling contains `muro__r`. The
  # leftover slice is unused, so the search must not bind it.
  test "a rendered name that contains muro__r does not bind the leftover" do
    book = decoy_book()
    src = emit!("decoy", book, ProbeDecoyFast)
    body = fun_src(src, "countDecoy")
    assert body =~ "muro__r"
    refute body =~ ":binary.part"
    refute body =~ "muro__r ="
    [{ProbeDecoyFast, _}] = Code.compile_string(src)

    bins = ["", "a", "\n", "a\nb\n", :binary.copy("a", 64)]
    assert_eval(ProbeDecoyFast, :countDecoy, book, "countDecoy", bins)
    assert call(ProbeDecoyFast, :countDecoy, ["a\nb\n"]) == 2

    assert reductions(fn -> call(ProbeDecoyFast, :countDecoy, [:binary.copy("a", 4_000)]) end) <
             1_000
  end

  test "a two-octet line-feed scan is :binary.match and agrees with Eval" do
    book = nn_book()
    src = emit!("nn", book, ProbeNnFast)
    body = fun_src(src, "nnFold")
    assert body =~ ":binary.match(muro__s, muro_needle_pat_0())"
    assert src =~ ":binary.compile_pattern(<<10, 10>>)"
    refute body =~ "0xFFFFFFFFFFFFFFFF"
    refute body =~ "recur.("
    [{ProbeNnFast, _}] = Code.compile_string(src)

    bins = [
      "",
      "\n",
      "\n\n",
      "a\n\nb",
      "\n\n\n",
      "ab",
      :binary.copy("a", 80) <> "\n\n",
      :binary.copy("\n", 5),
      <<10, 0, 10, 10>>,
      :binary.copy("a", 200)
    ]

    for bin <- bins do
      assert call(ProbeNnFast, :nnFold, [bin]) == nn_oracle(bin)
    end

    assert_eval(ProbeNnFast, :nnFold, book, "nnFold", bins)

    big = :binary.copy("a", 16_384)
    assert call(ProbeNnFast, :nnFold, [big]) == nn_oracle(big)
    assert reductions(fn -> call(ProbeNnFast, :nnFold, [big]) end) < 1_000
  end

  test "a stop test the printer cannot render still matches Eval" do
    book = eqi_book()
    src = emit!("eqi", book, ProbeEqiFast)
    body = fun_src(src, "countEqi")
    assert body =~ "muro__off >= muro__n"
    refute body =~ "== 1"
    [{ProbeEqiFast, _}] = Code.compile_string(src)

    bins = ["", "a", "\n", "\n\n", :binary.copy(<<10>>, 2), :binary.copy(<<10>>, 500), "\n\n\n\n"]
    assert_eval(ProbeEqiFast, :countEqi, book, "countEqi", bins)
    assert call(ProbeEqiFast, :countEqi, [:binary.copy(<<10>>, 500)]) == 3
  end

  test "a class scan is one compiled pattern and agrees with Eval" do
    book = class_book()
    src = emit!("class", book, ProbeClassFast)
    assert src =~ "@muro_cls_1 [<<0>>]"
    assert src =~ "@on_load :muro_init_pats"
    assert src =~ "@compile {:inline, muro_cls_pat_0: 0}"
    assert src =~ "defp muro_cls_pat_0"
    assert src =~ ":binary.compile_pattern(@muro_cls_0)"
    refute src =~ ":muro_miss"
    body = fun_src(src, "wsFold")
    assert body =~ ":binary.match(muro__bin, muro_cls_pat_0())"
    assert body =~ "Bitwise.bor"
    refute body =~ "recur.("
    refute body =~ ":binary.compile_pattern"
    [{ProbeClassFast, _}] = Code.compile_string(src)

    bins = [
      "",
      " ",
      "\t",
      "a",
      "  a",
      "\n",
      <<0>>,
      <<9, 32, 65>>,
      :binary.copy(" ", 40) <> "\n",
      :binary.copy(<<32>>, 80) <> <<0>>,
      :binary.copy("\t", 12),
      <<255, 32>>,
      " \t \t"
    ]

    assert_eval(ProbeClassFast, :wsFold, book, "wsFold", bins)
    assert_eval(ProbeClassFast, :nulFold, book, "nulFold", bins)
    assert call(ProbeClassFast, :wsFold, [:binary.copy(" ", 20)]) == 20
    assert call(ProbeClassFast, :wsFold, ["a"]) == 9_223_372_036_854_775_808
    assert call(ProbeClassFast, :nulFold, ["abc"]) == 3
    assert call(ProbeClassFast, :nulFold, [<<0>>]) == 9_223_372_036_854_775_808

    spaces = :binary.copy(" ", 16_384)
    assert call(ProbeClassFast, :wsFold, [spaces]) == 16_384
    # A 254-octet pattern is heavier than a one-octet needle, and still
    # far under a closure walk of the same slice.
    assert reductions(fn -> call(ProbeClassFast, :wsFold, [spaces]) end) < 4_000
    assert reductions(fn -> call(ProbeClassFast, :wsFold, [spaces <> "\n"]) end) < 4_000

    assert reductions(fn -> call(ProbeClassFast, :nulFold, [:binary.copy("a", 16_384)]) end) <
             1_000
  end

  test "a class scan matches Eval on every octet, a long run, and random slices" do
    book = class_book()
    src = emit!("class-oracle", book, ProbeClassOracle)
    [{ProbeClassOracle, _}] = Code.compile_string(src)
    :rand.seed(:exsss, {330, 1, 1})

    bins =
      Enum.map(0..255, &<<&1>>) ++
        [
          :binary.copy(" ", 300) <> "x",
          :binary.copy(<<255>>, 400),
          :binary.copy(<<0>>, 3),
          ""
        ] ++
        Enum.map(1..24, fn _ -> rand_bin(:rand.uniform(48) - 1) end)

    assert_eval(ProbeClassOracle, :wsFold, book, "wsFold", bins)
    assert_eval(ProbeClassOracle, :nulFold, book, "nulFold", bins)

    funs = looped!(book)
    {_param, loop} = loop_term!(funs, "wsFold")
    assert {:ok, 9_223_372_036_854_775_808, comp} = Muro.Emit.FoldFast.class_lower(funs, loop)
    assert 10 in comp
    refute 32 in comp
    refute 9 in comp
  end

  test "an empty class, an empty complement, and a small stop stay honest" do
    book = spans_book()
    src = emit!("spans", book, ProbeSpans)
    [{ProbeSpans, _}] = Code.compile_string(src)
    stop = 9_223_372_036_854_775_808
    long = :binary.copy(<<255>>, 300)

    empty = fun_src(src, "emptyFold")
    assert empty =~ ":binary.match"
    refute empty =~ "recur.("
    assert call(ProbeSpans, :emptyFold, [""]) == 0
    assert call(ProbeSpans, :emptyFold, ["a"]) == stop
    assert call(ProbeSpans, :emptyFold, [<<0>>]) == stop

    all = fun_src(src, "allFold")
    assert all =~ "byte_size("
    refute all =~ "recur.("
    assert call(ProbeSpans, :allFold, [:binary.copy("a", 300)]) == 300
    assert call(ProbeSpans, :allFold, [""]) == 0

    plain = fun_src(src, "plainFold")
    assert plain =~ "byte_size("
    refute plain =~ "recur.("
    assert call(ProbeSpans, :plainFold, [:binary.copy("a", 300)]) == 300
    assert call(ProbeSpans, :plainFold, [""]) == 0

    gap = fun_src(src, "gapFold")
    assert gap =~ "muro_fold_"
    refute gap =~ "recur.("
    refute gap =~ "byte_size("
    refute gap =~ ":binary.match"
    assert call(ProbeSpans, :gapFold, [""]) == 0
    assert call(ProbeSpans, :gapFold, ["ab"]) == 2
    assert call(ProbeSpans, :gapFold, [long]) == 3

    small = fun_src(src, "smallFold")
    assert small =~ "muro_fold_"
    refute small =~ "recur.("
    refute small =~ ":binary.match"
    refute small =~ "byte_size("
    assert call(ProbeSpans, :smallFold, [long]) == 256
    assert call(ProbeSpans, :smallFold, [<<255, 255>>]) == 2
    assert call(ProbeSpans, :smallFold, ["a"]) == 256

    mid = fun_src(src, "midFold")
    assert mid =~ "muro_fold_"
    refute mid =~ "recur.("
    refute mid =~ ":binary.match"
    assert call(ProbeSpans, :midFold, [long]) == 300
    assert call(ProbeSpans, :midFold, ["a"]) == 4_294_967_296

    bins = ["", "a", <<255>>, <<255, 0>>, long, :binary.copy(" ", 40)]
    assert_eval(ProbeSpans, :emptyFold, book, "emptyFold", bins)
    assert_eval(ProbeSpans, :allFold, book, "allFold", bins)
    assert_eval(ProbeSpans, :plainFold, book, "plainFold", bins)
    assert_eval(ProbeSpans, :gapFold, book, "gapFold", ["", "a", "ab", "abc", "abcd", long])

    assert_eval(ProbeSpans, :smallFold, book, "smallFold", [
      <<255>>,
      <<255, 255>>,
      "a",
      <<0>>,
      long
    ])

    assert_eval(ProbeSpans, :midFold, book, "midFold", [<<255>>, "a", long])

    funs = looped!(book)

    for name <- ["smallFold", "midFold", "gapFold"] do
      {_param, loop} = loop_term!(funs, name)
      {:loop, _, {on, _, _}, _, {an, :u64, _}, _, _, _, body} = loop
      assert Muro.Emit.FoldFast.class_of(funs, body, on, an) == :no
      assert Muro.Emit.FoldFast.class_lower(funs, loop) == :no
    end

    {_param, empty_loop} = loop_term!(funs, "emptyFold")
    assert {:ok, ^stop, complement} = Muro.Emit.FoldFast.class_lower(funs, empty_loop)
    assert complement == Enum.to_list(0..255)

    {_param, all_loop} = loop_term!(funs, "allFold")
    assert {:ok, 0, []} = Muro.Emit.FoldFast.class_lower(funs, all_loop)

    {_param, plain_loop} = loop_term!(funs, "plainFold")
    assert {:ok, 0, []} = Muro.Emit.FoldFast.class_lower(funs, plain_loop)
  end

  # The probe module is compiled from emitted source at runtime.
  defp call(mod, fun, args), do: apply(mod, fun, args)

  defp emit!(stem, book, mod) do
    dir = Path.join(System.tmp_dir!(), "muro-fold-fast-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, stem <> ".muro")
    File.write!(path, book)

    case Muro.emit_file(path, mod) do
      {:ok, src} -> src
      other -> flunk("emit failed: #{inspect(other)}")
    end
  end

  defp fun_src(src, name) do
    src |> String.split("def #{name}(") |> Enum.at(1) |> String.split("\n  def ") |> hd()
  end

  defp reductions(fun) do
    parent = self()
    ref = make_ref()

    spawn(fn ->
      before = :erlang.process_info(self(), :reductions) |> elem(1)
      fun.()
      afterr = :erlang.process_info(self(), :reductions) |> elem(1)
      send(parent, {ref, afterr - before})
    end)

    receive do
      {^ref, n} -> n
    after
      5_000 -> flunk("timed out")
    end
  end

  defp crlf_oracle(bin) do
    Enum.reduce(:binary.bin_to_list(bin), 0, fn b, a ->
      st = Bitwise.band(a, 7)
      ix = Bitwise.bsr(a, 3)

      cond do
        st == 4 -> a
        b == 13 and st == 2 -> pack(3, ix + 1)
        b == 13 -> pack(1, ix + 1)
        b == 10 and st == 1 -> pack(2, ix + 1)
        b == 10 and st == 3 -> pack(4, ix + 1)
        true -> pack(0, ix + 1)
      end
    end)
  end

  defp gated_oracle(bin) do
    Enum.reduce(:binary.bin_to_list(bin), 0, fn b, a ->
      ix = div(a, 8)
      st = Bitwise.band(a, 7)

      cond do
        ix == 5 and st == 2 -> a
        ix == 5 and b == 10 and st == 1 -> pack(2, ix + 1)
        ix == 5 and b == 10 -> pack(1, ix + 1)
        ix == 5 -> pack(0, ix + 1)
        true -> pack(0, ix + 1)
      end
    end)
  end

  defp pack(st, ix), do: Bitwise.bor(st, Bitwise.bsl(ix, 3))

  defp assert_eval(mod, fun, book, name, bins) do
    looped = looped!(book)
    {param, term} = loop_term!(looped, name)

    for bin <- bins do
      got = call(mod, fun, [bin])

      case Muro.IR.Eval.eval(looped, term, %{param => {:bytes, bin}}, fuel: 80_000) do
        {:ok, {:word, :u64, n}} ->
          assert got == n, "#{name} on #{inspect(bin)}: elixir #{got}, eval #{n}"

        other ->
          flunk("eval #{name} on #{inspect(bin)}: #{inspect(other)}")
      end
    end
  end

  defp looped!(book) do
    dir = Path.join(System.tmp_dir!(), "muro-fold-fast-ir-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "p.muro")
    File.write!(path, book)
    {:ok, loaded} = Muro.Load.file(path)
    book = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, image} = Muro.IR.elaborate(book)
    shared = Muro.IR.Share.funs(image)
    Muro.IR.Loop.funs(shared, book: book)
  end

  defp loop_term!(funs, name) do
    fun = Enum.find(funs, &(&1.name == name)) || flunk("no fun #{name}")

    case find_loop(fun.body) do
      {param, loop} -> {param, loop}
      nil -> flunk("no loop in #{name}: #{inspect(fun.body, limit: 20)}")
    end
  end

  defp find_loop({:loop, _, _, _, _, _, {:var, param}, _, _} = loop), do: {param, loop}

  defp find_loop(t) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.find_value(&find_loop/1)
  end

  defp find_loop(t) when is_list(t), do: Enum.find_value(t, &find_loop/1)
  defp find_loop(_), do: nil

  defp nn_oracle(bin) do
    Enum.reduce(:binary.bin_to_list(bin), 0, fn b, a ->
      st = Bitwise.band(a, 7)
      ix = Bitwise.bsr(a, 3)

      cond do
        st == 2 -> a
        b == 10 and st == 1 -> pack(2, ix + 1)
        b == 10 -> pack(1, ix + 1)
        true -> pack(0, ix + 1)
      end
    end)
  end

  defp rand_bin(0), do: <<>>

  defp rand_bin(n) do
    IO.iodata_to_binary(for _ <- 1..n, do: <<:rand.uniform(256) - 1>>)
  end

  defp spans_book do
    """
    import "std:bool.muro"

    def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
      λ (x : U8) → λ (y : U8) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def u64nil : run Π (n : U64) → Bool :=
      λ (n : U64) →
        match (eqi n (toU64 0)) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def bit63 : run U64 :=
      toU64 9223372036854775808

    def stop256 : run U64 :=
      toU64 256

    def stop32 : run U64 :=
      toU64 4294967296

    def emptyStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc bit63)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 0)) motive (λ _ → U64)
                | true => ori acc bit63
                | false => ori acc bit63)
          | false => acc

    def emptyFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → emptyStep b acc)
          s

    def allStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc bit63)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 0)) motive (λ _ → U64)
                | true => addi acc (toU64 1)
                | false => addi acc (toU64 1))
          | false => acc

    def allFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → allStep b acc)
          s

    def smallStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc stop256)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 255)) motive (λ _ → U64)
                | true => addi acc (toU64 1)
                | false => ori acc stop256)
          | false => acc

    def smallFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → smallStep b acc)
          s

    def midStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc stop32)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 255)) motive (λ _ → U64)
                | true => addi acc (toU64 1)
                | false => ori acc stop32)
          | false => acc

    def midFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → midStep b acc)
          s

    def u64eq : run Π (x : U64) → Π (y : U64) → Bool :=
      λ (x : U64) → λ (y : U64) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def plainStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u8eq b (toU8 0)) motive (λ _ → U64)
          | true => addi acc (toU64 1)
          | false => addi acc (toU64 1)

    def plainFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → plainStep b acc)
          s

    def gapStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64eq acc (toU64 3)) motive (λ _ → U64)
          | true => acc
          | false =>
              (match (u8eq b (toU8 0)) motive (λ _ → U64)
                | true => addi acc (toU64 1)
                | false => addi acc (toU64 1))

    def gapFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → gapStep b acc)
          s
    """
  end

  defp class_book do
    """
    import "std:bool.muro"

    def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
      λ (x : U8) → λ (y : U8) →
        match (eqi x y) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def u64nil : run Π (n : U64) → Bool :=
      λ (n : U64) →
        match (eqi n (toU64 0)) motive (λ _ → Bool)
          | wtrue => true
          | wfalse => false

    def leadWS : run Π (+ b : U8) → Bool :=
      λ (+ b : U8) → or (u8eq b (toU8 32)) (u8eq b (toU8 9))

    def clsStop : run U64 :=
      toU64 9223372036854775808

    def leadStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc clsStop)) motive (λ _ → U64)
          | true =>
              (match (leadWS b) motive (λ _ → U64)
                | true => addi acc (toU64 1)
                | false => ori acc clsStop)
          | false => acc

    def wsFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → leadStep b acc)
          s

    def nulStep : run Π (b : U8) → Π (+ acc : U64) → U64 :=
      λ (b : U8) → λ (+ acc : U64) →
        match (u64nil (andi acc clsStop)) motive (λ _ → U64)
          | true =>
              (match (u8eq b (toU8 0)) motive (λ _ → U64)
                | true => ori acc clsStop
                | false => addi acc (toU64 1))
          | false => acc

    def nulFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (acc : U64) → nulStep b acc)
          s
    """
  end

  defp word_ops do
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
    """
  end

  defp crlf_book do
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
    """
  end

  defp count_book do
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

    def seeStop : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
      λ (+ b : U8) → λ (+ n : U64) →
        match (u64eq n (toU64 3)) motive (λ _ → U64)
          | true => n
          | false =>
              (match (u8eq b (toU8 10)) motive (λ _ → U64)
                | true => addi n (toU64 1)
                | false => n)

    def countStop : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → seeStop b n)
          s
    """
  end

  defp gated_book do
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

    def gatedByte : run Π (+ b : U8) → Π (+ a : U64) → U64 :=
      λ (+ b : U8) → λ (+ a : U64) →
        match (u64eq (endIx a) (toU64 5)) motive (λ _ → U64)
          | true =>
              (match (u64eq (endSt a) (toU64 2)) motive (λ _ → U64)
                | true => a
                | false =>
                    (match (u8eq b (toU8 10)) motive (λ _ → U64)
                      | true =>
                          (match (u64eq (endSt a) (toU64 1)) motive (λ _ → U64)
                            | true => packEnd (toU64 2) (addi (endIx a) (toU64 1))
                            | false => packEnd (toU64 1) (addi (endIx a) (toU64 1)))
                      | false => packEnd (toU64 0) (addi (endIx a) (toU64 1))))
          | false => packEnd (toU64 0) (addi (endIx a) (toU64 1))

    def gatedFold : run Π (+ s : Slice) → U64 :=
      λ (+ s : Slice) →
        sliceFold U64 (packEnd (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → gatedByte b a)
          s
    """
  end

  defp named_book do
    word_ops() <>
      """
      def seeStop : run Π (+ b : U8) → Π (+ a : U64) → U64 :=
        λ (+ b : U8) → λ (+ a : U64) →
          match (u64eq a (toU64 3)) motive (λ _ → U64)
            | true => a
            | false =>
                (match (u8eq b (toU8 10)) motive (λ _ → U64)
                  | true => addi a (toU64 1)
                  | false => a)

      def countNamed : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → seeStop b n)
            s
      """
  end

  defp hot_book(n) when n in [2, 3] do
    extra =
      if n == 3 do
        """
                  | false =>
                      (match (u8eq b (toU8 13)) motive (λ _ → U64)
                        | true => addi n (toU64 1)
                        | false => n)
        """
      else
        """
                  | false => n
        """
      end

    word_ops() <>
      """
      def see : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
        λ (+ b : U8) → λ (+ n : U64) →
          match (u8eq b (toU8 10)) motive (λ _ → U64)
            | true => addi n (toU64 1)
            | false =>
                (match (u8eq b (toU8 58)) motive (λ _ → U64)
                  | true => addi n (toU64 1)
      #{extra})

      def countHot : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → see b n)
            s
      """
  end

  defp rest_book do
    word_ops() <>
      """
      def addLen : run Π (n : U64) → Π (r : Slice) → U64 :=
        λ (n : U64) → λ (r : Slice) → addi n (sliceLen r)

      def seeRest : run Π (+ b : U8) → Π (+ r : Slice) → Π (+ n : U64) → U64 :=
        λ (+ b : U8) → λ (+ r : Slice) → λ (+ n : U64) →
          match (u8eq b (toU8 10)) motive (λ _ → U64)
            | true => addLen n r
            | false => n

      def sumRest : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (r : Slice) → λ (n : U64) → seeRest b r n)
            s
      """
  end

  defp decoy_book do
    word_ops() <>
      """
      def r__look : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
        λ (+ b : U8) → λ (+ n : U64) →
          match (u8eq b (toU8 10)) motive (λ _ → U64)
            | true => addi n (toU64 1)
            | false => n

      def countDecoy : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → r__look b n)
            s
      """
  end

  defp nn_book do
    word_ops() <>
      """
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

      def nnByte : run Π (+ b : U8) → Π (+ a : U64) → U64 :=
        λ (+ b : U8) → λ (+ a : U64) →
          match (u64eq (endSt a) (toU64 2)) motive (λ _ → U64)
            | true => a
            | false =>
                (match (u8eq b (toU8 10)) motive (λ _ → U64)
                  | true =>
                      (match (u64eq (endSt a) (toU64 1)) motive (λ _ → U64)
                        | true => packEnd (toU64 2) (addi (endIx a) (toU64 1))
                        | false => packEnd (toU64 1) (addi (endIx a) (toU64 1)))
                  | false => packEnd (toU64 0) (addi (endIx a) (toU64 1)))

      def nnFold : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (packEnd (toU64 0) (toU64 0))
            (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → nnByte b a)
            s
      """
  end

  defp eqi_book do
    word_ops() <>
      """
      def seeEqi : run Π (+ b : U8) → Π (+ a : U64) → U64 :=
        λ (+ b : U8) → λ (+ a : U64) →
          match (eqi a (toU64 3)) motive (λ _ → U64)
            | wtrue => a
            | wfalse =>
                (match (u8eq b (toU8 10)) motive (λ _ → U64)
                  | true => addi a (toU64 1)
                  | false => a)

      def countEqi : run Π (+ s : Slice) → U64 :=
        λ (+ s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (_r : Slice) → λ (a : U64) → seeEqi b a)
            s
      """
  end
end
