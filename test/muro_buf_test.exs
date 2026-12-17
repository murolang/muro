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
  end
end
