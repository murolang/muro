defmodule Muro.EmitNamedRefusalTest do
  use ExUnit.Case, async: false

  test "the first offending run is named, in book order" do
    book =
      book!("""
      def good : run Nat := 0

      def early : run Π (f : Π (x : Nat) → Nat) → Nat :=
        λ (f : Π (x : Nat) → Nat) → f 0

      data Cell : Type where
        cell : Π (n : U64) → Cell

      def late : run Opt (Cell × U64) := wsome (cell (toU64 7), toU64 1)
      """)

    line = "c:lambda: run early"

    assert {:error, ^line} = Muro.IR.elaborate(book)
    assert {:error, ^line} = Muro.Emit.C.prepare(book, "order")
    assert {:error, ^line} = Muro.Emit.Rust.render(book, "order")
    assert {:error, ^line} = Muro.Emit.Zig.render(book, "order")
    assert {:error, ^line} = Muro.Emit.Asm.render(book, "order")

    # The closures image elaborates the lambda and names the later run.
    assert {:error, {:named, "c:unsupported", "late"}} =
             Muro.IR.elaborate(book, closures: true)

    assert {:error, "c:unsupported in late"} = Muro.Emit.JS.render(book, "order")
  end

  test "a type-only F32 run emits on C, Rust, and Cortex-M4F, and names hold on non-FPU and refusing backends" do
    book =
      book!("""
      def hold : run Π (f : F32) → F32 :=
        λ (f : F32) → f
      """)

    assert {:ok, h, _c, _} = Muro.Emit.C.prepare(book, "hold")
    assert h =~ "float hold(float f);"
    assert {:ok, rs} = Muro.Emit.Rust.render(book, "hold")
    assert rs =~ "pub fn hold(f: f32) -> f32"
    assert {:ok, asm_m4f} = Muro.Emit.Asm.render(book, "hold", cpu: :cortex_m4f)
    assert asm_m4f =~ ".global hold"

    assert {:error,
            "asm:scope: run hold: parameter f has layout F32 (target cortex-m0 has no FPU; use --asm-cpu cortex-m4f or cortex-m7)"} =
             Muro.Emit.Asm.render(book, "hold")

    line = "c:machine: run hold"
    assert {:error, ^line} = Muro.Emit.Zig.render(book, "hold")
    assert {:error, "c:machine in hold (F32)"} = Muro.Emit.JS.render(book, "hold")
  end

  test "Tensor names addT, and the operator line is unchanged" do
    book =
      book!("""
      def addT : run Π (- n : I64) → Π (+ t : Tensor I64 n) → Tensor I64 n :=
        λ (- n : I64) → λ (+ t : Tensor I64 n) → addt t t
      """)

    line = "c:machine: run addT"
    assert {:error, ^line} = Muro.IR.elaborate(book)
    assert {:error, {:named, "c:machine", "addT"}} = Muro.IR.elaborate(book, closures: true)
    assert {:error, ^line} = Muro.Emit.C.prepare(book, "addT")
    assert {:error, ^line} = Muro.Emit.Rust.render(book, "addT")
    assert {:error, ^line} = Muro.Emit.Zig.render(book, "addT")
    assert {:error, "c:machine in addT (Tensor)"} = Muro.Emit.JS.render(book, "addT")
  end

  test "wsome of a pair is c:unsupported and names that run" do
    book =
      book!("""
      data Cell : Type where
        cell : Π (n : U64) → Cell

      def wrapped : run Opt (Cell × U64) := wsome (cell (toU64 7), toU64 1)
      """)

    line = "c:unsupported: run wrapped"
    assert {:error, ^line} = Muro.IR.elaborate(book)
    assert {:error, ^line} = Muro.Emit.C.prepare(book, "wrapped")
    assert {:error, ^line} = Muro.Emit.Rust.render(book, "wrapped")
    assert {:error, ^line} = Muro.Emit.Zig.render(book, "wrapped")
    assert {:error, "c:unsupported in wrapped"} = Muro.Emit.JS.render(book, "wrapped")
  end

  test "Opt of unboxed data in a field names the type when no run carries it" do
    book =
      book!("""
      unboxed data W : Type where
        w : Π (n : U64) → W

      data Box : Type where
        box : Π (o : Opt W) → Box

      def z : run Nat := 0
      """)

    line = "c:unboxed: type Box: Opt of unboxed data"
    {:ok, funs} = Muro.IR.elaborate(book)
    assert Muro.IR.Rep.check(funs, book) == {:error, line}
    assert Muro.Emit.C.prepare(book, "box") == {:error, line}
    assert Muro.Emit.Zig.render(book, "box") == {:error, line}
  end

  test "a Nat run still emits" do
    book = book!("def n : run Nat := 0\n")
    assert {:ok, _, _, _} = Muro.Emit.C.prepare(book, "n")
    assert {:ok, _} = Muro.Emit.Rust.render(book, "n")
    assert {:ok, _} = Muro.Emit.Zig.render(book, "n")
    assert {:ok, _} = Muro.Emit.Asm.render(book, "n")
  end

  defp book!(src) do
    dir = Path.join(System.tmp_dir!(), "muro_named_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "book.muro")
    File.write!(path, src)

    case Muro.Load.file(path) do
      {:ok, book} -> book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      {:error, msg} -> flunk(msg)
    end
  end
end
