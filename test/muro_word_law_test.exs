defmodule Muro.WordLawTest do
  use ExUnit.Case, async: true

  alias Muro.{Check, Parser}

  @shape "wlaw accepts associativity, commutativity, and left and right identity of addi, muli, andi, ori, and xori at U8, U32, U64, and I64"

  test "addi is associative, commutative, and unital at U32" do
    src = """
    def addi-assoc : evidence
        Π (x : U32) → Π (y : U32) → Π (z : U32) →
        {addi (addi x y) z ≡ addi x (addi y z) : U32} :=
      λ (x : U32) → λ (y : U32) → λ (z : U32) → wlaw

    def addi-comm : evidence
        Π (x : U32) → Π (y : U32) →
        {addi x y ≡ addi y x : U32} :=
      λ (x : U32) → λ (y : U32) → wlaw

    def addi-idl : evidence
        Π (x : U32) → {addi (toU32 0) x ≡ x : U32} :=
      λ (x : U32) → wlaw

    def addi-idr : evidence
        Π (x : U32) → {addi x (toU32 0) ≡ x : U32} :=
      λ (x : U32) → wlaw
    """

    assert check_src(src) == :ok
  end

  test "muli, andi, ori, and xori identities are the residue constants" do
    src = """
    def muli-idl : evidence
        Π (x : U32) → {muli (toU32 1) x ≡ x : U32} :=
      λ (x : U32) → wlaw

    def muli-idr : evidence
        Π (x : U32) → {muli x (toU32 1) ≡ x : U32} :=
      λ (x : U32) → wlaw

    def andi-idl : evidence
        Π (x : U32) → {andi (toU32 4294967295) x ≡ x : U32} :=
      λ (x : U32) → wlaw

    def andi-idr : evidence
        Π (x : U32) → {andi x (toU32 4294967295) ≡ x : U32} :=
      λ (x : U32) → wlaw

    def ori-idl : evidence
        Π (x : U8) → {ori (toU8 0) x ≡ x : U8} :=
      λ (x : U8) → wlaw

    def xori-idr : evidence
        Π (x : U64) → {xori x (toU64 0) ≡ x : U64} :=
      λ (x : U64) → wlaw

    def wrapped-zero : evidence
        Π (x : U32) → {addi (toU32 4294967296) x ≡ x : U32} :=
      λ (x : U32) → wlaw
    """

    assert check_src(src) == :ok
  end

  test "the five operations are associative at I64" do
    ops = ["addi", "muli", "andi", "ori", "xori"]

    src =
      Enum.map_join(ops, "\n\n", fn op ->
        """
        def #{op}-assoc-i64 : evidence
            Π (x : I64) → Π (y : I64) → Π (z : I64) →
            {#{op} (#{op} x y) z ≡ #{op} x (#{op} y z) : I64} :=
          λ (x : I64) → λ (y : I64) → λ (z : I64) → wlaw
        """
      end)

    assert check_src(src) == :ok
  end

  test "a flipped identity and a swapped associativity are refused" do
    flipped = """
    def bad : evidence
        Π (x : U32) → {x ≡ addi (toU32 0) x : U32} :=
      λ (x : U32) → wlaw
    """

    assert {:error, msg} = check_src(flipped)
    assert msg =~ @shape

    swapped = """
    def bad : evidence
        Π (x : U32) → Π (y : U32) → Π (z : U32) →
        {addi x (addi y z) ≡ addi (addi x y) z : U32} :=
      λ (x : U32) → λ (y : U32) → λ (z : U32) → wlaw
    """

    assert {:error, msg} = check_src(swapped)
    assert msg =~ @shape
  end

  test "subi is not a wrapping law" do
    src = """
    def bad : evidence
        Π (x : U32) → Π (y : U32) → Π (z : U32) →
        {subi (subi x y) z ≡ subi x (subi y z) : U32} :=
      λ (x : U32) → λ (y : U32) → λ (z : U32) → wlaw
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ @shape
  end

  test "wlaw is refused in run mode" do
    src = """
    def bad : run U32 := wlaw
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "no promotion: wlaw in run mode"
  end

  test "wlaw has no inferred type" do
    src = """
    def bad : evidence Nat := wlaw 0
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "wlaw requires an expected type"
  end

  test "wlaw takes no arguments" do
    assert {:ok, [d]} = Parser.parse("def bad : evidence {0 ≡ 0 : Nat} := refl")
    book = [Map.put(d, :body, {:word, :law, [:ze]})]
    assert {:error, msg} = Check.check_sig(book)
    assert msg =~ "wlaw takes no arguments"
  end

  test "evidence wlaw is erased and the run image is unchanged" do
    bare = "def n : run Nat := 0\n"

    linked = """
    def n : run Nat := 0
    def addi-assoc : evidence
        Π (x : U32) → Π (y : U32) → Π (z : U32) →
        {addi (addi x y) z ≡ addi x (addi y z) : U32} :=
      λ (x : U32) → λ (y : U32) → λ (z : U32) → wlaw
    """

    for backend <- [:elixir, :c, :rust, :zig, :js, :asm, :mbi] do
      left = emit!(bare, backend)
      right = emit!(linked, backend)
      assert left == right, inspect(backend)
      assert left =~ "n"
      refute left =~ "wlaw"
      refute left =~ "addi-assoc"
    end
  end

  defp check_src(src) do
    dir = tmp("check")
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    Muro.check_file(path)
  end

  defp emit!(src, backend) do
    assert {:ok, out} = emit_result(src, backend)
    out
  end

  defp emit_result(src, backend) do
    dir = tmp(Atom.to_string(backend))
    path = Path.join(dir, "same.muro")
    File.write!(path, src)

    case backend do
      :elixir ->
        Muro.emit_file(path, Same)

      :c ->
        with {:ok, files} <- Muro.emit_c(path, nif: false) do
          {:ok, files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)}
        end

      :rust ->
        with {:ok, files} <- Muro.emit_rust(path) do
          {:ok, files |> Enum.map_join("\n", &File.read!/1)}
        end

      :zig ->
        with {:ok, files} <- Muro.emit_zig(path) do
          {:ok, files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)}
        end

      :js ->
        with {:ok, files} <- Muro.emit_js(path) do
          {:ok, files |> Enum.sort() |> Enum.map_join("\n", &File.read!/1)}
        end

      :asm ->
        with {:ok, files} <- Muro.emit_asm(path) do
          {:ok, files |> Enum.map_join("\n", &File.read!/1)}
        end

      :mbi ->
        with {:ok, files} <- Muro.emit_mbi(path) do
          {:ok, files |> Enum.map_join(&File.read!/1)}
        end
    end
  end

  defp tmp(kind) do
    dir = Path.join(System.tmp_dir!(), "muro_wlaw_#{kind}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
