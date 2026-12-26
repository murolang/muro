defmodule Muro.ConvoyEmitTest do
  use ExUnit.Case, async: false

  @book """
  import "std:ord.muro"

  data Span : Type where
    span : Π (start : Nat) → Π (stop : Nat) → Π (- ord : Le (suc start) stop) → Span

  data Made : Type where
    none : Made
    made : Π (s : Span) → Made

  def make : run Π (+ start : Nat) → Π (+ stop : Nat) → Made :=
    λ (+ start : Nat) → λ (+ stop : Nat) →
      (match (compare start stop) motive (λ (o : Ordering) → Π (- h : CompareAt start stop o) → Made)
        | lt => λ (- h : Le (suc start) stop) → made (span start stop h)
        | eq => λ (- h : {start ≡ stop : Nat}) → none
        | gt => λ (- h : Le (suc stop) start) → none) (compare-sound start stop)
  """

  test "convoy match over compare-sound checks and emits to Elixir, muro run, Python, JS, Go, C, Rust, Zig, Rattle" do
    dir = tmp_dir()
    path = Path.join(dir, "convoy.muro")
    File.write!(path, @book)

    assert :ok = Muro.check_file(path)

    # Elixir emit + run
    assert {:ok, ex_src} = Muro.emit_file(path, ConvoyEmitElixirMod)

    on_exit(fn ->
      :code.delete(ConvoyEmitElixirMod)
      :code.purge(ConvoyEmitElixirMod)
    end)

    [{mod, _}] = Code.compile_string(ex_src)
    assert mod.make(2, 5) == {:made, {:span, 2, 5}}
    assert mod.make(5, 2) == :none
    assert mod.make(3, 3) == :none

    # muro run
    assert {:ok, "made (span 2 5)"} = Muro.Run.eval(path, "make", ["2", "5"])
    assert {:ok, "none"} = Muro.Run.eval(path, "make", ["5", "2"])
    assert {:ok, "none"} = Muro.Run.eval(path, "make", ["3", "3"])

    # Python emit
    assert {:ok, [py_path, _pyi]} = Muro.emit_python(path)
    py_src = File.read!(py_path)
    assert py_src =~ "def make("

    # JS emit
    assert {:ok, [mjs_path, _dts, _dmts]} = Muro.emit_js(path)
    assert File.read!(mjs_path) =~ "export function make("

    # Go emit
    assert {:ok, [go_path]} = Muro.emit_go(path)
    assert File.read!(go_path) =~ "func Make("

    # C, Rust, Zig, Rattle (closures: false)
    assert {:ok, [_h, c_path | _]} = Muro.emit_c(path)
    assert File.read!(c_path) =~ "make("
    assert {:ok, [rs_path]} = Muro.emit_rust(path)
    assert File.read!(rs_path) =~ "pub fn make("
    assert {:ok, [zig_path]} = Muro.emit_zig(path)
    assert File.read!(zig_path) =~ "pub fn make("
    assert {:ok, [rt_path]} = Muro.emit_rattle(path)
    assert File.read!(rt_path) =~ "pub fn make("
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_convoy_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
