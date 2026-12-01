defmodule Muro.IRLoopFuseTest do
  # Fold fusion in `Muro.IR.Loop`. The fused image is what `Muro.IR.Eval`
  # runs and what `Muro.Emit.C` compiles. `fuse: false` is the same
  # lowering without the join, so a test can see that a walk was removed.
  use ExUnit.Case, async: true

  alias Muro.IR
  alias Muro.IR.{Check, Eval, Loop}

  @moduletag timeout: 120_000

  @book """
  unboxed data St : Type where
    st : Π (+ n : U64) → Π (+ m : U64) → St

  unboxed data Two : Type where
    two : Π (+ a : U64) → Π (+ b : U64) → Two

  unboxed data Three : Type where
    three : Π (+ a : U64) → Π (+ b : U64) → Π (+ c : U64) → Three

  unboxed data Pair : Type where
    pair : Π (+ a : St) → Π (+ b : St) → Pair

  def stepN : run Π (b : U8) → Π (p : St) → St :=
    λ (_b : U8) → λ (p : St) →
      match p motive (λ _ → St) | st n m => st (addi n (toU64 1)) m

  def stepM : run Π (b : U8) → Π (p : St) → St :=
    λ (b : U8) → λ (p : St) →
      match p motive (λ _ → St) | st n m => st n (addi m (asU64 b))

  def bumpN : run Π (b : U8) → Π (p : St) → St :=
    λ (b : U8) → λ (p : St) →
      match p motive (λ _ → St) | st n m => st (addi n (asU64 b)) m

  def bumpM : run Π (b : U8) → Π (p : St) → St :=
    λ (b : U8) → λ (p : St) →
      match p motive (λ _ → St) | st n m => st n (addi m (asU64 b))

  def hold : run Π (b : U8) → Π (+ p : St) → St :=
    λ (b : U8) → λ (+ p : St) →
      match p motive (λ _ → St)
        | st n m =>
            (match (eqi n (toU64 0)) motive (λ _ → St)
              | wtrue => st (addi n (asU64 b)) m
              | wfalse => p)

  def sumTwo : run Π (p : Two) → U64 :=
    λ (p : Two) → match p motive (λ _ → U64) | two a b => addi a b

  def sumThree : run Π (p : Three) → U64 :=
    λ (p : Three) →
      match p motive (λ _ → U64) | three a b c => addi (addi a b) c

  def sumSt : run Π (p : St) → U64 :=
    λ (p : St) → match p motive (λ _ → U64) | st n m => addi n m

  def sumPair : run Π (p : Pair) → U64 :=
    λ (p : Pair) →
      match p motive (λ _ → U64)
        | pair a b =>
            match a motive (λ _ → U64)
              | st n _m =>
                  (match b motive (λ _ → U64) | st _n k => addi n k)

  def gate : run Π (b : U8) → Π (+ k : U64) → U64 :=
    λ (b : U8) → λ (+ k : U64) →
      match (eqi k (toU64 0)) motive (λ _ → U64)
        | wtrue => addi k (asU64 b)
        | wfalse => k

  def both : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumTwo (two
        (sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (toU64 1)) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (m : U64) → addi m (asU64 b)) s))

  def allThree : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumThree (three
        (sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (toU64 1)) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (m : U64) → addi m (asU64 b)) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (x : U64) → xori x (asU64 b)) s))

  def nestOk : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumTwo (sliceFold Two (two (toU64 0) (toU64 0))
        (λ (_b : U8) → λ (_r : Slice) → λ (p : Two) →
          match p motive (λ _ → Two)
            | two k _m =>
                two (addi k (toU64 1))
                  (sliceFold U64 (toU64 0)
                    (λ (c : U8) → λ (_q : Slice) → λ (m : U64) → addi m (asU64 c)) s))
        s)

  def carry : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (_b : U8) → λ (_r : Slice) → λ (p : St) →
            match p motive (λ _ → St) | st n m => st (addi n (toU64 1)) m) s)
        (λ (b : U8) → λ (_r : Slice) → λ (p : St) →
          match p motive (λ _ → St) | st n m => st n (addi m (asU64 b))) s)

  def carryCall : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (p : St) → stepN b p) s)
        (λ (b : U8) → λ (_r : Slice) → λ (p : St) → stepM b p) s)

  def split : run Π (+ s : Slice) → Π (+ t : Slice) → U64 :=
    λ (+ s : Slice) → λ (+ t : Slice) →
      sumTwo (two
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (asU64 b)) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (asU64 b)) t))

  def summed : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      addi
        (sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (toU64 1)) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (m : U64) → addi m (asU64 b)) s)

  def commute : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (_b : U8) → λ (_r : Slice) → λ (p : St) →
            match p motive (λ _ → St) | st n m => st (addi n m) m) s)
        (λ (b : U8) → λ (_r : Slice) → λ (p : St) →
          match p motive (λ _ → St) | st n m => st n (addi m (asU64 b))) s)

  def reads : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (_b : U8) → λ (_r : Slice) → λ (p : St) →
            match p motive (λ _ → St) | st n m => st (addi n (toU64 1)) m) s)
        (λ (_b : U8) → λ (_r : Slice) → λ (p : St) →
          match p motive (λ _ → St) | st n m => st n (addi m n)) s)

  def suffix : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (p : St) →
            match p motive (λ _ → St) | st n m => st (addi n (asU64 b)) m) s)
        (λ (b : U8) → λ (_r : Slice) → λ (p : St) →
          match p motive (λ _ → St) | st n m => st n (addi m (asU64 b)))
        (sliceUntil s (toU8 10)))

  def nestRest : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumTwo (sliceFold Two (two (toU64 0) (toU64 0))
        (λ (b : U8) → λ (rest : Slice) → λ (p : Two) →
          match p motive (λ _ → Two)
            | two k _m =>
                two (addi k (toU64 1))
                  (sliceFold U64 (toU64 0)
                    (λ (c : U8) → λ (_q : Slice) → λ (m : U64) →
                      addi m (asU64 (xori b c))) rest))
        s)

  def twins : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumPair (pair
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (p : St) → bumpN b p) s)
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (b : U8) → λ (_r : Slice) → λ (p : St) → bumpM b p) s))

  def early : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumSt (sliceFold St
        (sliceFold St (st (toU64 0) (toU64 0))
          (λ (_b : U8) → λ (_r : Slice) → λ (p : St) →
            match p motive (λ _ → St) | st n m => st (addi n (toU64 1)) m) s)
        (λ (b : U8) → λ (_r : Slice) → λ (p : St) → hold b p) s)

  def earlyTwo : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sumTwo (two
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (k : U64) → gate b k) s)
        (sliceFold U64 (toU64 0)
          (λ (b : U8) → λ (_r : Slice) → λ (m : U64) → addi m (asU64 b)) s))

  def same : run Π (+ s : Slice) → U64 :=
    λ (+ s : Slice) →
      sliceFold U64
        (sliceFold U64 (toU64 0)
          (λ (_b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (toU64 1)) s)
        (λ (b : U8) → λ (_r : Slice) → λ (k : U64) → addi k (asU64 b)) s
  """

  @fused ["both", "nestOk", "carry", "carryCall", "allThree"]
  @separate [
    "split",
    "summed",
    "commute",
    "reads",
    "suffix",
    "nestRest",
    "twins",
    "early",
    "earlyTwo",
    "same"
  ]
  @inputs ["", "a", "ab", "ab\n", "ab\ncd", "\n\n", <<0, 255, 10, 13>>]

  setup_all do
    dir = Path.join(System.tmp_dir!(), "muro_ir_fuse_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "fuse_book.muro")
    File.write!(path, @book)
    {:ok, book} = Muro.Load.file(path)
    emit = Muro.Prelude.for_emit(book)
    {:ok, plain} = IR.elaborate(emit)
    separate = Loop.funs(plain, book: emit, fuse: false)
    fused = Loop.funs(plain, book: emit)
    {:ok, dir: dir, emit: emit, plain: plain, separate: separate, fused: fused}
  end

  defp fun(funs, name), do: Enum.find(funs, &(&1.name == name))
  defp body(funs, name), do: fun(funs, name).body

  defp with_abort(funs, name, kind) do
    [_, step] = bfold_steps(fun(funs, name).body)

    Enum.map(funs, fn
      %{name: ^step} = fun ->
        body =
          case kind do
            :dead ->
              {:match, {:wrd, :u8, false, []},
               [{:arm, "wtrue", [], :abort}, {:arm, "wfalse", [], fun.body}]}

            :live ->
              {:let, "_abort", :unit, :affine, :abort, fun.body}
          end

        %{fun | body: body}

      fun ->
        fun
    end)
  end

  defp bfold_steps(t), do: bfold_steps(t, [])
  defp bfold_steps({:bfold, step, caps, z, s}, acc), do: bfold_steps([caps, z, s], acc ++ [step])
  defp bfold_steps(t, acc) when is_tuple(t), do: bfold_steps(Tuple.to_list(t), acc)
  defp bfold_steps(t, acc) when is_list(t), do: Enum.reduce(t, acc, &bfold_steps/2)
  defp bfold_steps(_, acc), do: acc

  defp assert_loops(funs, name, n) do
    got = Loop.loops(body(funs, name))

    assert got == n,
           "#{name}: #{got} loops, expected #{n}\n#{inspect(body(funs, name), pretty: true, limit: 50)}"
  end

  test "adjacent folds, a same-slice nest, and disjoint field updates are one walk", %{
    separate: separate,
    fused: fused
  } do
    for name <- @fused do
      assert_loops(separate, name, if(name == "allThree", do: 3, else: 2))
      assert_loops(fused, name, 1)
    end
  end

  test "three adjacent scalar folds of one slice are one walk", %{
    separate: separate,
    fused: fused
  } do
    assert_loops(separate, "allThree", 3)
    assert_loops(fused, "allThree", 1)
  end

  test "a fold that contains :abort is not joined, and Eval agrees with the separate folds", %{
    plain: plain,
    emit: emit
  } do
    # A dead `wtrue` arm holding `:abort`, as Share would leave it, and a
    # live `:abort` at the start of the second fold's step (the form
    # `matchEmpty` elaborates to).
    for kind <- [:dead, :live] do
      funs = with_abort(plain, "both", kind)
      separate = Loop.funs(funs, book: emit, fuse: false)
      fused = Loop.funs(funs, book: emit)
      assert_loops(separate, "both", 2)
      assert_loops(fused, "both", 2)

      for input <- @inputs do
        want = Eval.call(funs, "both", [{:bytes, input}])

        if kind == :dead or input == "" do
          assert {:ok, _} = want
        else
          assert want == {:error, :abort}
        end

        assert Eval.call(separate, "both", [{:bytes, input}]) == want
        assert Eval.call(fused, "both", [{:bytes, input}]) == want
      end
    end
  end

  test "a different slice, a cross read, a stop, a suffix, and a struct fold stay separate", %{
    separate: separate,
    fused: fused
  } do
    for name <- @separate do
      assert_loops(separate, name, 2)
      assert_loops(fused, name, 2)
    end
  end

  test "a stopped fold is still a stopped fold", %{fused: fused} do
    assert stopped?(body(fused, "early"))
    assert stopped?(body(fused, "earlyTwo"))
  end

  test "two in-place struct folds are not joined, and each update stays in place", %{fused: fused} do
    assert fun(fused, "bumpN").inout == "p"
    assert fun(fused, "bumpM").inout == "p"
    assert_loops(fused, "twins", 2)
  end

  test "Eval on the fused image agrees with Eval before fusion", %{
    plain: plain,
    separate: separate,
    fused: fused
  } do
    for input <- @inputs, {name, args} <- calls(input) do
      want = Eval.call(plain, name, args)
      assert {:ok, _} = want
      assert Eval.call(separate, name, args) == want, name
      assert Eval.call(fused, name, args) == want, name
    end
  end

  test "Check accepts the fused image and still rejects a bad loop and a bad inout", %{
    emit: emit,
    fused: fused
  } do
    assert Check.check(fused, book: emit) == :ok

    {:call, _, [{:loop, caps, o, r, a, z, s, stop, _b}]} = body(fused, "both")

    funs =
      replace(fused, "both", %{
        fun(fused, "both")
        | body: {:loop, caps, o, r, a, z, s, stop, {:var, "outer"}}
      })

    assert {:error, errs} = Check.check(funs, book: emit)
    assert Enum.any?(errs, &String.contains?(&1, "free variable outer"))

    marked = replace(fused, "both", Map.put(fun(fused, "both"), :inout, "s"))
    assert {:error, errs} = Check.check(marked, book: emit)

    assert Enum.any?(errs, &String.contains?(&1, "does not have the return layout")),
           inspect(errs)
  end

  test "compiled C agrees with Eval, and a fused run is one loop", %{
    dir: dir,
    emit: emit,
    plain: plain
  } do
    {:ok, {h, c}} = Muro.Emit.C.render(Muro.Grade.erase_book(emit), "fuse_book")

    for name <- @fused do
      assert length(Regex.scan(~r/while \(/, c_fun(c, "uint64_t #{name}("))) == 1,
             "#{name} whiles:\n#{c_fun(c, "uint64_t #{name}(")}"
    end

    assert length(Regex.scan(~r/while \(/, c_fun(c, "uint64_t nestRest("))) == 2
    assert length(Regex.scan(~r/while \(/, c_fun(c, "uint64_t twins("))) == 2
    assert c =~ ~r/static void muro__io_/

    File.write!(Path.join(dir, "fuse_book.h"), h)
    File.write!(Path.join(dir, "fuse_book.c"), c)
    File.write!(Path.join(dir, "main.c"), main_c())

    {out, status} =
      System.cmd(
        "cc",
        ~w(-Wall -Wextra -Werror -std=c11 -O2 fuse_book.c main.c -o main),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {got, 0} = System.cmd(Path.join(dir, "main"), [])
    assert got == expected(plain)
  end

  defp stopped?(t) do
    case t do
      {:loop, _, _, _, _, _, _, stop, _body} when stop != :none -> true
      t when is_tuple(t) -> t |> Tuple.to_list() |> Enum.any?(&stopped?/1)
      t when is_list(t) -> Enum.any?(t, &stopped?/1)
      _ -> false
    end
  end

  defp replace(funs, name, f), do: Enum.map(funs, &if(&1.name == name, do: f, else: &1))

  defp calls(input) do
    s = [{:bytes, input}]
    t = [{:bytes, input}, {:bytes, "x" <> input}]
    ones = for name <- @fused ++ (@separate -- ["split"]), do: {name, s}
    ones ++ [{"split", t}]
  end

  defp c_fun(src, head) do
    [_, rest] = String.split(src, "\n" <> head, parts: 2)
    [text | _] = String.split(rest, "\n}\n", parts: 2)
    text
  end

  defp main_c do
    cases =
      @inputs
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {input, i} ->
        bytes = input |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)
        extra = "x" <> input
        eb = extra |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)

        decl = fn name, bin, list ->
          if bin == "",
            do: "static const uint8_t #{name}[1] = {0};",
            else: "static const uint8_t #{name}[] = {#{list}};"
        end

        runs =
          (@fused ++ (@separate -- ["split"]))
          |> Enum.map_join("\n", fn name ->
            "printf(\"%llu\\n\", (unsigned long long)#{name}(s));"
          end)

        """
          {
            #{decl.("b#{i}", input, bytes)}
            #{decl.("e#{i}", extra, eb)}
            muro__slice s = {b#{i}, #{byte_size(input)}};
            muro__slice t = {e#{i}, #{byte_size(extra)}};
            #{runs}
            printf("%llu\\n", (unsigned long long)split(s, t));
          }
        """
      end)

    """
    #include <stdio.h>
    #include "fuse_book.h"
    int main(void) {
    #{cases}
      return 0;
    }
    """
  end

  defp expected(plain) do
    Enum.map_join(@inputs, "", fn input ->
      Enum.map_join(calls(input), "", fn {name, args} ->
        {:ok, {:word, :u64, n}} = Eval.call(plain, name, args)
        "#{n}\n"
      end)
    end)
  end
end
