defmodule Muro.ReprErasedTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Emit, Parser, Repr}

  test "an erased field is not a host field, in every position" do
    assert :ok = sig(first_erased())
    assert :ok = sig(last_erased())
    assert :ok = sig(middle_erased())
    assert :ok = sig(several_erased())
    assert :ok = sig(mixed_qty())

    for src <- [first_erased(), last_erased(), middle_erased(), several_erased(), mixed_qty()] do
      book = parsed(src)
      assert {:ok, _} = Repr.plans(book, Emit.elixir_names(book))
      assert {:ok, _} = Emit.Go.Repr.plans(book)
    end
  end

  test "a grade pair stays a field, because the host value keeps it" do
    src = """
    data Box : Type where
      mk : Π (n : (0, 0) Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """

    msg = "3:1: repr Box: constructor mk has 2 fields but the shape binds 1"
    assert sig(src) == {:error, msg}
    book = parsed(src)
    assert Repr.plans(book, Emit.elixir_names(book)) == {:error, msg}
  end

  test "a later field still names the erased field it depends on" do
    src = """
    data Hold (n : Nat) : Type where
      hold : Hold n
    data Box : Type where
      mk : Π (- n : Nat) → Π (+ v : Hold n) → Box
    repr Box := integer
    """

    assert {:error, msg} = sig(src)
    assert msg =~ "constructor mk field 0 has type Hold n"
    refute msg =~ "field 1"

    book = parsed(src)
    assert {:error, plans} = Repr.plans(book, Emit.elixir_names(book))
    assert plans =~ "field 0 has type Hold n"
  end

  test "decode and encode use the live fields only" do
    mod = elixir!(first_erased(), ReprErasedFirst)
    assert {:ok, {:mk, 4}, table} = mod.decode_box(4)
    assert mod.encode_box({:mk, 4}, table) == 4

    mod = elixir!(middle_erased(), ReprErasedMiddle)
    assert {:ok, {:mk, 1, true}, table} = mod.decode_box({1, true})
    assert mod.encode_box({:mk, 1, true}, table) == {1, true}

    mod = elixir!(mixed_qty(), ReprErasedMixed)
    assert {:ok, {:mk, 2, false}, table} = mod.decode_box({2, false})
    assert mod.encode_box({:mk, 2, false}, table) == {2, false}
  end

  test "JavaScript repr checks one live field" do
    dir = tmp("js")
    path = Path.join(dir, "box.muro")
    File.write!(path, first_erased() <> "\ndef zero : run Nat := 0\n")
    assert {:ok, [mjs, _dts, _dmts]} = Muro.emit_js(path)
    source = File.read!(mjs)
    assert source =~ ~s|muro_repr_is_ctor(value, "mk", 1)|
    assert source =~ "value.fields[0]"
    refute source =~ ~s|muro_repr_is_ctor(value, "mk", 2)|
  end

  test "an erased proof does not stop List from being a host list" do
    dir = tmp("list")
    path = Path.join(dir, "elist.muro")

    File.write!(path, """
    data Bool : Type where
      true : Bool
      false : Bool

    data List (A : Type) : Type where
      nil : List A
      cons : Π (x : A) → Π (- p : Nat) → Π (xs : List A) → List A

    def keep : run Π (xs : List Bool) → List Bool :=
      λ (xs : List Bool) → xs
    """)

    assert {:ok, [_mjs, dts, _dmts]} = Muro.emit_js(path)

    assert File.read!(dts) =~
             "export function keep__js(xs: readonly boolean[]): readonly boolean[];"
  end

  defp first_erased do
    """
    data Box : Type where
      mk : Π (- n : Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """
  end

  defp last_erased do
    """
    data Box : Type where
      mk : Π (+ v : Nat) → Π (- p : Nat) → Box
    repr Box := integer
    """
  end

  defp middle_erased do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Box : Type where
      mk : Π (+ a : Nat) → Π (- p : Nat) → Π (+ b : Bool) → Box
    repr Bool := boolean
    repr Box := tuple { integer, boolean }
    """
  end

  defp several_erased do
    """
    data Box : Type where
      mk : Π (- a : Nat) → Π (- b : Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """
  end

  defp mixed_qty do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Box : Type where
      mk : Π (%1 x : Nat) → Π (- p : Nat) → Π (+ y : Bool) → Box
    repr Bool := boolean
    repr Box := tuple { integer, boolean }
    """
  end

  defp parsed(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp sig(src), do: Check.check_sig(parsed(src))

  defp elixir!(src, mod) do
    dir = tmp(Atom.to_string(mod))
    path = Path.join(dir, "box.muro")
    File.write!(path, src <> "\ndef zero : run Nat := 0\n")
    assert {:ok, source} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.delete(mod)
      :code.purge(mod)
    end)

    [{^mod, _}] = Code.compile_string(source)
    mod
  end

  defp tmp(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_re_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
