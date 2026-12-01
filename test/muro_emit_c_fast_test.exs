defmodule Muro.EmitCFastTest do
  # In-place twins of helpers, a 256-entry table for a short literal
  # fold, and an open-coded scan for a short `sliceUntil` / `sliceAfter`.
  use ExUnit.Case, async: true

  alias Muro.IR
  alias Muro.IR.Eval

  @io """
  unboxed data Acc : Type where
    acc : Π (+ n : U64) → Π (+ m : U64) → Acc

  def tweak : run Π (st : Acc) → Π (b : U8) → Acc :=
    λ (st : Acc) → λ (b : U8) →
      match st motive (λ _ → Acc)
        | acc n m =>
            (match (eqi b (toU8 10)) motive (λ _ → Acc)
              | wtrue => acc (addi n (toU64 1)) (addi m (toU64 1))
              | wfalse => acc (addi n (toU64 1)) m)

  def adjust : run Π (st : Acc) → Π (b : U8) → Acc :=
    λ (st : Acc) → λ (b : U8) → tweak st b

  def bump : run Π (b : U8) → Π (st : Acc) → Acc :=
    λ (b : U8) → λ (st : Acc) → adjust st b

  def scan : run Π (+ s : Slice) → Acc :=
    λ (+ s : Slice) →
      sliceFold Acc (acc (toU64 0) (toU64 0))
        (λ (b : U8) → λ (_r : Slice) → λ (st : Acc) → bump b st)
        s

  def nOf : run Π (st : Acc) → U64 :=
    λ (st : Acc) → match st motive (λ _ → U64) | acc n _ => n

  def mOf : run Π (st : Acc) → U64 :=
    λ (st : Acc) → match st motive (λ _ → U64) | acc _ m => m
  """

  @neg """
  unboxed data Acc : Type where
    acc : Π (+ n : U64) → Π (+ m : U64) → Acc

  data Cell : Type where
    cell : Π (+ n : U64) → Cell

  def pick : run Π (st : Acc) → Π (other : Acc) → Π (b : U8) → Acc :=
    λ (st : Acc) → λ (other : Acc) → λ (b : U8) →
      match (eqi b (toU8 10)) motive (λ _ → Acc)
        | wtrue => other
        | wfalse => st

  def bumpPick : run Π (b : U8) → Π (st : Acc) → Acc :=
    λ (b : U8) → λ (st : Acc) → pick st (acc (toU64 9) (toU64 9)) b

  def scanPick : run Π (+ s : Slice) → Acc :=
    λ (+ s : Slice) →
      sliceFold Acc (acc (toU64 0) (toU64 0))
        (λ (b : U8) → λ (_r : Slice) → λ (st : Acc) → bumpPick b st)
        s

  def rebuild : run Π (st : Acc) → Acc :=
    λ (st : Acc) →
      match st motive (λ _ → Acc)
        | acc n m => acc (addi n (toU64 1)) m

  def bumpFresh : run Π (b : U8) → Π (st : Acc) → Acc :=
    λ (_b : U8) → λ (st : Acc) → rebuild (acc (toU64 1) (toU64 2))

  def scanFresh : run Π (+ s : Slice) → Acc :=
    λ (+ s : Slice) →
      sliceFold Acc (acc (toU64 0) (toU64 0))
        (λ (b : U8) → λ (_r : Slice) → λ (st : Acc) → bumpFresh b st)
        s

  def add1 : run Π (n : U64) → U64 :=
    λ (n : U64) → addi n (toU64 1)

  def tally : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sliceFold U64 (toU64 0)
        (λ (_b : U8) → λ (_r : Slice) → λ (n : U64) → add1 n)
        s

  def grow : run Π (c : Cell) → Cell :=
    λ (c : Cell) →
      match c motive (λ _ → Cell)
        | cell n => cell (addi n (toU64 1))

  def cells : run Π (+ s : Slice) → Cell :=
    λ (+ s : Slice) →
      sliceFold Cell (cell (toU64 0))
        (λ (_b : U8) → λ (_r : Slice) → λ (c : Cell) → grow c)
        s

  def countThen : run Π (st : Acc) → Π (s : Slice) → Acc :=
    λ (st : Acc) → λ (s : Slice) →
      match st motive (λ _ → Acc)
        | acc a m =>
            acc (addi a (sliceFold U64 (toU64 0)
              (λ (b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (asU64 b))
              s)) m

  def bumpCount : run Π (b : U8) → Π (s : Slice) → Π (st : Acc) → Acc :=
    λ (_b : U8) → λ (s : Slice) → λ (st : Acc) → countThen st s

  def scanCount : run Π (+ s : Slice) → Acc :=
    λ (+ s : Slice) →
      sliceFold Acc (acc (toU64 0) (toU64 0))
        (λ (b : U8) → λ (_r : Slice) → λ (st : Acc) → bumpCount b s st)
        s

  def nOf : run Π (st : Acc) → U64 :=
    λ (st : Acc) → match st motive (λ _ → U64) | acc n _ => n

  def mOf : run Π (st : Acc) → U64 :=
    λ (st : Acc) → match st motive (λ _ → U64) | acc _ m => m

  def cellOf : run Π (c : Cell) → U64 :=
    λ (c : Cell) → match c motive (λ _ → U64) | cell n => n
  """

  @fold """
  def lower : run Π (+ b : U8) → U8 :=
    λ (+ b : U8) →
      match (lti b (toU8 65)) motive (λ _ → U8)
        | wtrue => b
        | wfalse =>
            (match (lti (toU8 90) b) motive (λ _ → U8)
              | wtrue => b
              | wfalse => addi b (toU8 32))

  def lastLower : run U8 :=
    sliceFold U8 (toU8 0)
      (λ (b : U8) → λ (_r : Slice) → λ (_n : U8) → lower b)
      (b"AbC")

  def lowStep : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
    λ (+ b : U8) → λ (+ n : U64) →
      match (lti b (toU8 97)) motive (λ _ → U64)
        | wtrue => n
        | wfalse =>
            (match (lti (toU8 122) b) motive (λ _ → U64)
              | wtrue => n
              | wfalse => addi n (toU64 1))

  def countLow : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → lowStep b n)
      (b"AbC!")

  def sumLit : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → addi n (asU64 b))
      (b"\\x01\\x02")

  def sumDyn : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sliceFold U64 (toU64 0)
        (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → addi n (asU64 b))
        s

  def sumEmpty : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → addi n (asU64 b))
      (b"")

  def sumOne : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (_b : U8) → λ (_r : Slice) → λ (n : U64) → addi n (toU64 1))
      (b"AbC")

  def sumRest : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (b : U8) → λ (rest : Slice) → λ (n : U64) →
        addi n (addi (asU64 b) (sliceLen rest)))
      (b"AbC")

  def gate : run Π (+ b : U8) → Π (+ n : U64) → U64 :=
    λ (+ b : U8) → λ (+ n : U64) →
      match (eqi n (toU64 0)) motive (λ _ → U64)
        | wtrue => asU64 b
        | wfalse => n

  def gated : run U64 :=
    sliceFold U64 (toU64 0)
      (λ (b : U8) → λ (_r : Slice) → λ (n : U64) → gate b n)
      (b"AbC")

  def mixed : run U32 :=
    sliceFold U32 (toU32 0)
      (λ (b : U8) → λ (_r : Slice) → λ (h : U32) →
        muli (xori h (asU32 b)) (toU32 16777619))
      (b"a")
  """

  @scan """
  def method : run Slice := sliceUntil (b"GET /x") (toU8 32)
  def whole : run Slice := sliceUntil (b"GET") (toU8 32)
  def path : run Slice := sliceAfter (b"GET /x") (toU8 32)
  def noPath : run Slice := sliceAfter (b"GET") (toU8 32)
  def emptyU : run Slice := sliceUntil (b"") (toU8 32)
  def emptyA : run Slice := sliceAfter (b"") (toU8 10)
  def at0 : run Slice := sliceUntil (b" GET") (toU8 32)
  def atEndU : run Slice := sliceUntil (b"GET ") (toU8 32)
  def atEndA : run Slice := sliceAfter (b"GET ") (toU8 32)
  def midU : run Slice := sliceUntil (b"AB CD") (toU8 32)
  def midA : run Slice := sliceAfter (b"AB CD") (toU8 32)
  def wide : run Slice := sliceUntil (b"012345678") (toU8 57)
  def wideA : run Slice := sliceAfter (b"012345678") (toU8 57)
  def dyn : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceUntil s (toU8 10)
  def dynA : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceAfter s (toU8 10)
  def tiny : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceUntil (slice s (toU64 0) (toU64 2)) (toU8 32)
  def tinyA : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceAfter (slice s (toU64 0) (toU64 2)) (toU8 32)
  def nest : run Π (+ s : Slice) → Slice :=
    λ (+ s : Slice) → sliceUntil (sliceUntil s (toU8 10)) (toU8 32)
  """

  @inputs [
    {"empty", ""},
    {"ab", "ab"},
    {"nl", "\n"},
    {"anb", "a\nb"}
  ]

  test "a helper called from an in-place twin is itself a twin" do
    dir = tmp_dir()
    {h, c, plain} = emit!(dir, "io", @io)

    assert h =~ "Acc tweak(Acc "
    assert h =~ "Acc adjust(Acc "
    assert h =~ "Acc bump("
    refute h =~ "Acc *"
    refute h =~ "muro__io_"

    scan = fun_body(c, "scan")
    assert [_, called] = Regex.run(~r/(muro__io_\d+)\([^;\n]*&\w+\)/, scan)
    bump = fun_body(c, called)
    assert [_, adjust] = Regex.run(~r/(muro__io_\d+)\(/, bump)
    refute bump =~ ~r/\b(adjust|tweak|bump)\(/
    refute bump =~ "Acc "

    step = fun_body(c, adjust)
    assert step =~ ~r/muro__io_\d+\(/
    refute step =~ "tweak("

    assert length(io_names(c)) == 3

    got = link!(dir, "io", io_main())
    assert got == io_expected(plain)
  end

  test "a helper that does not return the updated struct stays by value" do
    dir = tmp_dir()
    {h, c, plain} = emit!(dir, "neg", @neg)

    refute h =~ "Acc *"
    refute h =~ "muro__io_"
    assert h =~ "Acc pick(Acc "
    assert h =~ "Acc rebuild(Acc "
    assert h =~ "Acc countThen(Acc "
    assert c =~ "uint64_t add1(uint64_t "
    assert c =~ "Cell *grow(Cell *"
    refute c =~ "uint64_t *"
    refute c =~ "Cell **"

    bodies = Enum.map(io_names(c), &fun_body(c, &1))
    assert length(bodies) == 3
    assert Enum.any?(bodies, &(&1 =~ "pick("))
    assert Enum.any?(bodies, &(&1 =~ "rebuild("))
    assert Enum.any?(bodies, &(&1 =~ "countThen("))
    refute Enum.any?(bodies, &(&1 =~ ~r/muro__io_\d+\(/))

    refute fun_body(c, "cells") =~ "muro__io_"
    refute fun_body(c, "tally") =~ "muro__io_"
    assert fun_body(c, "cells") =~ "grow("

    got = link!(dir, "neg", neg_main())
    assert got == neg_expected(plain)
  end

  test "a fold of a short literal is a 256-entry table" do
    dir = tmp_dir()
    {_h, c, plain} = emit!(dir, "fold", @fold)

    for name <- ~w(lastLower countLow sumLit) do
      body = fun_body(c, name)
      assert body =~ "[256]", name
      refute body =~ "while", name
    end

    for name <- ~w(sumDyn sumEmpty sumOne sumRest gated mixed) do
      body = fun_body(c, name)
      refute body =~ "[256]", name
      assert body =~ "while", name
    end

    got = link!(dir, "fold", fold_main())
    assert got == fold_expected(plain)
  end

  test "a short sliceUntil or sliceAfter is an open scan" do
    dir = tmp_dir()
    {_h, c, plain} = emit!(dir, "scanb", @scan)

    for name <- ~w(method whole path noPath emptyU emptyA at0 atEndU atEndA midU midA tiny tinyA) do
      body = fun_body(c, name)
      refute body =~ "memchr", name
      refute body =~ "muro__slice_until", name
      refute body =~ "muro__slice_after", name
    end

    for name <- ~w(wide wideA dyn dynA nest) do
      body = fun_body(c, name)
      assert body =~ ~r/muro__slice_(until|after)\(/, name
      refute body =~ "memchr", name
    end

    assert fun_body(c, "muro__slice_until") =~ "memchr"
    assert fun_body(c, "muro__slice_after") =~ "memchr"

    got = link!(dir, "scanb", scan_main())
    assert got == scan_expected(plain)
  end

  defp emit!(dir, stem, book) do
    path = Path.join(dir, stem <> ".muro")
    File.write!(path, book)
    assert {:ok, loaded} = Muro.Load.file(path)
    emit = Muro.Prelude.for_emit(loaded)
    assert {:ok, plain} = IR.elaborate(emit)
    assert {:ok, {h, c}} = Muro.Emit.C.render(Muro.Grade.erase_book(emit), stem)
    File.write!(Path.join(dir, stem <> ".h"), h)
    File.write!(Path.join(dir, stem <> ".c"), c)
    {h, c, plain}
  end

  defp link!(dir, stem, main) do
    File.write!(Path.join(dir, "main.c"), main)
    cc!(dir, stem <> ".c", stem <> ".o")
    cc!(dir, "main.c", "main.o")

    {link, status} =
      System.cmd("cc", [stem <> ".o", "main.o", "-o", "main"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, link
    {out, status} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert status == 0, out
    out
  end

  defp cc!(dir, src, obj) do
    {out, status} =
      System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11 -c) ++ [src, "-o", obj],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_c_fast_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp io_names(src) do
    ~r/static void (muro__io_\d+)\(/
    |> Regex.scan(src)
    |> Enum.map(fn [_, name] -> name end)
    |> Enum.uniq()
  end

  defp fun_body(src, name) do
    pat = ~r/(?<![A-Za-z0-9_])#{Regex.escape(name)}\s*\(/
    find_body(src, pat, 0, name)
  end

  defp find_body(src, pat, from, name) do
    case Regex.run(pat, src, return: :index, offset: from) do
      [{pos, len}] ->
        open = pos + len - 1
        close = match_one(src, open, ?(, ?))
        nxt = skip_ws(src, close + 1)

        if nxt < byte_size(src) and :binary.at(src, nxt) == ?{ do
          bend = match_one(src, nxt, ?{, ?})
          binary_part(src, nxt, bend - nxt + 1)
        else
          find_body(src, pat, pos + 1, name)
        end

      _ ->
        flunk("no definition of #{name}")
    end
  end

  defp match_one(src, open_at, open, close), do: walk(src, open_at + 1, 1, open, close)

  defp walk(_src, i, 0, _open, _close), do: i - 1

  defp walk(src, i, depth, open, close) do
    case :binary.at(src, i) do
      ^open -> walk(src, i + 1, depth + 1, open, close)
      ^close -> walk(src, i + 1, depth - 1, open, close)
      _ -> walk(src, i + 1, depth, open, close)
    end
  end

  defp skip_ws(src, i) when i >= byte_size(src), do: i

  defp skip_ws(src, i) do
    case :binary.at(src, i) do
      c when c in [?\s, ?\n, ?\t, ?\r] -> skip_ws(src, i + 1)
      _ -> i
    end
  end

  defp word!(funs, name, args) do
    assert {:ok, {:word, _, n}} = Eval.call(funs, name, args)
    n
  end

  defp bytes!(funs, name, args) do
    assert {:ok, {:bytes, bin}} = Eval.call(funs, name, args)
    bin
  end

  defp acc_line(funs, name, bin) do
    assert {:ok, acc} = Eval.call(funs, name, [{:bytes, bin}])
    "#{name} #{word!(funs, "nOf", [acc])} #{word!(funs, "mOf", [acc])}\n"
  end

  defp io_expected(plain) do
    Enum.map_join(@inputs, "", fn {tag, bin} ->
      assert {:ok, acc} = Eval.call(plain, "scan", [{:bytes, bin}])
      "#{tag} #{word!(plain, "nOf", [acc])} #{word!(plain, "mOf", [acc])}\n"
    end)
  end

  defp io_main do
    rows =
      Enum.map_join(@inputs, "\n", fn {tag, bin} ->
        bytes = bin |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)

        decl =
          if bin == "",
            do: "static const uint8_t b_#{tag}[1] = {0};",
            else: "static const uint8_t b_#{tag}[] = {#{bytes}};"

        """
          {
            #{decl}
            muro__slice s = {b_#{tag}, #{byte_size(bin)}};
            Acc a = scan(s);
            printf("#{tag} %llu %llu\\n",
              (unsigned long long)nOf(a), (unsigned long long)mOf(a));
          }
        """
      end)

    """
    #include <stdio.h>
    #include "io.h"
    int main(void) {
    #{rows}
      return 0;
    }
    """
  end

  defp neg_expected(plain) do
    Enum.map_join(@inputs, "", fn {_tag, bin} ->
      scans =
        Enum.map_join(["scanPick", "scanFresh", "scanCount"], "", &acc_line(plain, &1, bin))

      n = word!(plain, "tally", [{:bytes, bin}])
      assert {:ok, cell} = Eval.call(plain, "cells", [{:bytes, bin}])
      c = word!(plain, "cellOf", [cell])
      scans <> "len #{n} #{c}\n"
    end)
  end

  defp neg_main do
    rows =
      Enum.map_join(@inputs, "\n", fn {tag, bin} ->
        bytes = bin |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)

        decl =
          if bin == "",
            do: "static const uint8_t b_#{tag}[1] = {0};",
            else: "static const uint8_t b_#{tag}[] = {#{bytes}};"

        """
          {
            #{decl}
            muro__slice s = {b_#{tag}, #{byte_size(bin)}};
            Acc p = scanPick(s);
            Acc f = scanFresh(s);
            Acc c = scanCount(s);
            printf("scanPick %llu %llu\\n",
              (unsigned long long)nOf(p), (unsigned long long)mOf(p));
            printf("scanFresh %llu %llu\\n",
              (unsigned long long)nOf(f), (unsigned long long)mOf(f));
            printf("scanCount %llu %llu\\n",
              (unsigned long long)nOf(c), (unsigned long long)mOf(c));
            printf("len %llu %llu\\n",
              (unsigned long long)tally(s), (unsigned long long)cellOf(cells(s)));
          }
        """
      end)

    """
    #include <stdio.h>
    #include "neg.h"
    int main(void) {
    #{rows}
      return 0;
    }
    """
  end

  defp fold_expected(plain) do
    [
      "lastLower #{word!(plain, "lastLower", [])}",
      "countLow #{word!(plain, "countLow", [])}",
      "sumLit #{word!(plain, "sumLit", [])}",
      "sumEmpty #{word!(plain, "sumEmpty", [])}",
      "sumOne #{word!(plain, "sumOne", [])}",
      "sumRest #{word!(plain, "sumRest", [])}",
      "gated #{word!(plain, "gated", [])}",
      "mixed #{word!(plain, "mixed", [])}",
      "sumDyn #{word!(plain, "sumDyn", [{:bytes, <<1, 2>>}])}",
      "sumDyn0 #{word!(plain, "sumDyn", [{:bytes, ""}])}",
      "sumDynAbc #{word!(plain, "sumDyn", [{:bytes, "AbC"}])}"
    ]
    |> Enum.map_join("\n", & &1)
    |> Kernel.<>("\n")
  end

  defp fold_main do
    """
    #include <stdio.h>
    #include "fold.h"
    int main(void) {
      printf("lastLower %u\\n", (unsigned)lastLower());
      printf("countLow %llu\\n", (unsigned long long)countLow());
      printf("sumLit %llu\\n", (unsigned long long)sumLit());
      printf("sumEmpty %llu\\n", (unsigned long long)sumEmpty());
      printf("sumOne %llu\\n", (unsigned long long)sumOne());
      printf("sumRest %llu\\n", (unsigned long long)sumRest());
      printf("gated %llu\\n", (unsigned long long)gated());
      printf("mixed %llu\\n", (unsigned long long)mixed());
      {
        static const uint8_t a[] = {1, 2};
        printf("sumDyn %llu\\n", (unsigned long long)sumDyn((muro__slice){a, 2}));
      }
      printf("sumDyn0 %llu\\n",
        (unsigned long long)sumDyn((muro__slice){(const uint8_t *)"", 0}));
      {
        static const uint8_t a[] = {65, 98, 67};
        printf("sumDynAbc %llu\\n", (unsigned long long)sumDyn((muro__slice){a, 3}));
      }
      return 0;
    }
    """
  end

  defp show_line(name, bin) do
    bytes = bin |> :binary.bin_to_list() |> Enum.map_join(" ", &Integer.to_string/1)

    if bytes == "" do
      "#{name} #{byte_size(bin)}\n"
    else
      "#{name} #{byte_size(bin)} #{bytes}\n"
    end
  end

  defp scan_expected(plain) do
    closed =
      ~w(method whole path noPath emptyU emptyA at0 atEndU atEndA midU midA wide wideA)
      |> Enum.map_join("", fn name -> show_line(name, bytes!(plain, name, [])) end)

    dyn =
      [
        {"dyn", "dyn", "ab\ncd"},
        {"dynA", "dynA", "ab\ncd"},
        {"nest", "nest", "GET /x\nMORE"},
        {"tiny", "tiny", "ab\ncd"},
        {"tinyA", "tinyA", "ab\ncd"},
        {"dyn0", "dyn", ""},
        {"dynA0", "dynA", ""},
        {"tiny0", "tiny", ""},
        {"tinySp", "tiny", " XY"},
        {"tinyMiss", "tinyA", "ABYZ"},
        {"tinyEnd", "tinyA", "A Z"},
        {"tinyHit", "tiny", "A CD"},
        {"tinyAfter", "tinyA", "A CD"}
      ]
      |> Enum.map_join("", fn {tag, name, bin} ->
        show_line(tag, bytes!(plain, name, [{:bytes, bin}]))
      end)

    flags = """
    ptr at0 1
    ptr emptyU 1
    ptr atEndA 1
    ptr noPath 1
    ptr tiny0 1
    ptr tinyMiss 1
    ptr tinyEnd 1
    ptr tinyHit 1
    ptr tinyAfter 1
    """

    closed <> dyn <> flags
  end

  defp scan_main do
    shows =
      ~w(method whole path noPath emptyU emptyA at0 atEndU atEndA midU midA wide wideA)
      |> Enum.map_join("\n", &"  show(\"#{&1}\", #{&1}());")

    """
    #include <stdio.h>
    #include "scanb.h"

    static void show(const char *name, muro__slice s) {
      size_t i;
      printf("%s %zu", name, s.n);
      for (i = 0; i < s.n; i++) printf(" %u", (unsigned)s.p[i]);
      printf("\\n");
    }

    int main(void) {
    #{shows}
      {
        static const uint8_t buf[] = {97, 98, 10, 99, 100};
        muro__slice s = {buf, 5};
        show("dyn", dyn(s));
        show("dynA", dynA(s));
      }
      {
        static const uint8_t buf[] = {71, 69, 84, 32, 47, 120, 10, 77, 79, 82, 69};
        show("nest", nest((muro__slice){buf, sizeof buf}));
      }
      {
        static const uint8_t buf[] = {97, 98, 10, 99, 100};
        muro__slice s = {buf, 5};
        show("tiny", tiny(s));
        show("tinyA", tinyA(s));
      }
      show("dyn0", dyn((muro__slice){(const uint8_t *)"", 0}));
      show("dynA0", dynA((muro__slice){(const uint8_t *)"", 0}));
      show("tiny0", tiny((muro__slice){(const uint8_t *)"", 0}));
      {
        static const uint8_t spx[] = {32, 88, 89};
        show("tinySp", tiny((muro__slice){spx, 3}));
      }
      {
        static const uint8_t abyz[] = {65, 66, 89, 90};
        show("tinyMiss", tinyA((muro__slice){abyz, 4}));
      }
      {
        static const uint8_t asp[] = {65, 32, 90};
        show("tinyEnd", tinyA((muro__slice){asp, 3}));
      }
      {
        static const uint8_t mid[] = {65, 32, 67, 68};
        show("tinyHit", tiny((muro__slice){mid, 4}));
        show("tinyAfter", tinyA((muro__slice){mid, 4}));
      }
      {
        muro__slice a = at0();
        muro__slice e = emptyU();
        muro__slice z = atEndA();
        muro__slice m = noPath();
        muro__slice ea = emptyA();
        printf("ptr at0 %d\\n", a.n == 0 && a.p != m.p);
        printf("ptr emptyU %d\\n", e.n == 0 && e.p == m.p && e.p == ea.p);
        printf("ptr atEndA %d\\n", z.n == 0 && z.p != m.p);
        printf("ptr noPath %d\\n", m.n == 0 && ea.p == m.p);
      }
      {
        static uint8_t spx[] = {32, 88, 89};
        muro__slice u = tiny((muro__slice){spx, 3});
        printf("ptr tiny0 %d\\n", u.n == 0 && u.p == spx);
      }
      {
        static uint8_t abyz[] = {65, 66, 89, 90};
        muro__slice m = tinyA((muro__slice){abyz, 4});
        printf("ptr tinyMiss %d\\n", m.n == 0 && m.p == noPath().p);
      }
      {
        static uint8_t asp[] = {65, 32, 90};
        muro__slice e = tinyA((muro__slice){asp, 3});
        printf("ptr tinyEnd %d\\n", e.n == 0 && e.p == asp + 2);
      }
      {
        static uint8_t mid[] = {65, 32, 67, 68};
        muro__slice u = tiny((muro__slice){mid, 4});
        muro__slice a = tinyA((muro__slice){mid, 4});
        printf("ptr tinyHit %d\\n", u.n == 1 && u.p == mid && u.p[0] == 65);
        printf("ptr tinyAfter %d\\n", a.n == 0 && a.p == mid + 2);
      }
      return 0;
    }
    """
  end
end
