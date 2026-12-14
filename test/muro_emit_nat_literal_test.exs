defmodule Muro.EmitNatLiteralTest do
  use ExUnit.Case, async: false

  @n 100_000
  @book """
  def natlit : run Nat := #{@n}

  def same : evidence {natlit ≡ #{@n} : Nat} := refl
  """

  # A chain this deep is the nested-successor bug. One muro__suc of a
  # variable, or two of a hand-written suc (suc 0), stays short of it.
  @chain "muro__suc(muro__suc(muro__suc(muro__suc(muro__suc("

  setup do
    dir = Path.join(System.tmp_dir!(), "muro_natlit_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "natlit.muro")
    File.write!(path, @book)
    on_exit(fn -> File.rm_rf!(dir) end)
    %{dir: dir, path: path}
  end

  test "JavaScript emits a BigInt and node loads it", %{dir: dir, path: path} do
    assert {:ok, [mjs, _dts, _dmts]} = Muro.emit_js(path)
    source = File.read!(mjs)
    assert source =~ "100000n"
    refute source =~ @chain

    case System.find_executable("node") do
      nil ->
        :ok

      node ->
        uri = "file://" <> mjs

        script =
          "import('#{uri}').then((m) => { if (m.natlit() !== 100000n) process.exit(1) }).catch((e) => { console.error(e); process.exit(1) })"

        {out, status} =
          System.cmd(node, ["-e", script], cd: dir, stderr_to_stdout: true)

        assert status == 0, out
    end
  end

  test "Elixir emits an integer and evaluates it", %{path: path} do
    assert {:ok, src} = Muro.emit_file(path, Natlit)
    assert src =~ "100000"
    refute src =~ @chain
    [{mod, _bin}] = Code.compile_string(src)
    assert apply(mod, :natlit, []) == @n
  end

  test "Rust emits a u64 literal and rustc runs it", %{dir: dir, path: path} do
    assert {:ok, [rs]} = Muro.emit_rust(path)
    source = File.read!(rs)
    assert source =~ "100000u64"
    refute source =~ @chain
    compile_rust(dir, rs)
  end

  test "Go emits a big.Int literal and go test runs it", %{dir: dir, path: path} do
    assert {:ok, [go]} = Muro.emit_go(path)
    source = File.read!(go)
    assert source =~ "big.NewInt(100000)"
    refute source =~ @chain
    compile_go(dir, source)
  end

  test "Zig emits a native integer and zig runs it", %{dir: dir, path: path} do
    assert {:ok, [zig]} = Muro.emit_zig(path)
    source = File.read!(zig)
    assert source =~ "@as(muro__Nat, 100000)"
    refute source =~ @chain
    compile_zig(dir, zig)
  end

  test "C emits a uint64 literal and cc runs it", %{dir: dir, path: path} do
    assert {:ok, [h, c | _]} = Muro.emit_c(path, nif: false)
    source = File.read!(c)
    assert source =~ "UINT64_C(100000)"
    refute source =~ @chain
    compile_c(dir, h, c)
  end

  test "Lean emits a Nat literal and lean elaborates it", %{dir: dir, path: path} do
    assert {:ok, [lean]} = Muro.emit_lean(path)
    source = File.read!(lean)
    assert source =~ "100000"
    refute source =~ @chain
    compile_lean(dir, lean)
  end

  test "Haskell emits a Natural literal", %{path: path} do
    assert {:ok, [hs]} = Muro.emit_haskell(path)
    source = File.read!(hs)
    assert source =~ "100000"
    refute source =~ @chain

    case System.find_executable("ghc") do
      nil ->
        :ok

      ghc ->
        {out, status} = System.cmd(ghc, ["-c", hs], stderr_to_stdout: true)
        assert status == 0, out
    end
  end

  test "V emits a u64 literal and v runs it", %{dir: dir, path: path} do
    assert {:ok, [v]} = Muro.emit_v(path)
    source = File.read!(v)
    assert source =~ "u64(100000)"
    refute source =~ @chain
    compile_v(dir)
  end

  test "equation backends print the numeral", %{path: path} do
    assert {:ok, %{source: ex}} = Muro.emit_exunit(path, NatlitTest)
    assert ex =~ "100000"
    refute ex =~ @chain

    assert {:ok, %{source: py}} = Muro.emit_pytest(path)
    assert py =~ "100000"
    refute py =~ @chain

    assert {:ok, %{source: rs}} = Muro.emit_rust_test(path)
    assert rs =~ "100000"
    refute rs =~ @chain

    assert {:ok, %{source: cs}} = Muro.emit_csharp_test(path)
    assert cs =~ "100000"
    refute cs =~ @chain

    assert {:ok, %{source: fs}} = Muro.emit_fsharp_test(path)
    assert fs =~ "100000"
    refute fs =~ @chain
  end

  test "WGSL does not nest successors for this book", %{path: path} do
    case Muro.emit_wgsl(path) do
      {:ok, text} -> refute text =~ @chain
      {:error, msg} -> refute msg =~ @chain
    end
  end

  test "assembly keeps a small numeral as Peano calls" do
    dir = Path.join(System.tmp_dir!(), "muro_natlit_asm_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "two.muro")
    File.write!(path, "def two : run Nat := 2\n")

    try do
      assert {:ok, [s]} = Muro.emit_asm(path)
      source = File.read!(s)
      assert source =~ "bl muro_suc\n  bl muro_suc"
    after
      File.rm_rf!(dir)
    end
  end

  test "the beam image keeps a small numeral as Peano" do
    dir = Path.join(System.tmp_dir!(), "muro_natlit_mbi_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "three.muro")
    File.write!(path, "def three : run Nat := 3\n")

    try do
      assert {:ok, [mbi]} = Muro.emit_mbi(path)
      source = File.read!(mbi)
      assert source =~ "(gsu (gsu (gsu gze)))"
    after
      File.rm_rf!(dir)
    end
  end

  defp compile_rust(dir, rs) do
    case System.find_executable("rustc") do
      nil ->
        :ok

      rustc ->
        copy = Path.join(dir, "natlit_main.rs")

        File.write!(
          copy,
          File.read!(rs) <>
            "\nfn main() {\n    if natlit() != 100000u64 { panic!(\"natlit\"); }\n}\n"
        )

        {out, status} =
          System.cmd(rustc, ["--edition", "2021", copy, "-o", "natlitbin"],
            cd: dir,
            stderr_to_stdout: true
          )

        assert status == 0, out
        {rout, rstatus} = System.cmd(Path.join(dir, "natlitbin"), [], stderr_to_stdout: true)
        assert rstatus == 0, rout
    end
  end

  defp compile_go(dir, source) do
    case System.find_executable("go") do
      nil ->
        :ok

      go ->
        File.write!(Path.join(dir, "natlit_test.go"), """
        package natlit

        import (
        \t"math/big"
        \t"testing"
        )

        func TestNatlit(t *testing.T) {
        \tn, err := Natlit()
        \tif err != nil {
        \t\tt.Fatal(err)
        \t}
        \tif n.Cmp(big.NewInt(100000)) != 0 {
        \t\tt.Fatalf("got %s", n.String())
        \t}
        }
        """)

        {out, status} = System.cmd(go, ["mod", "init", "natlit"], cd: dir, stderr_to_stdout: true)
        assert status == 0, out
        assert source =~ "func Natlit("
        {tout, tstatus} = System.cmd(go, ["test"], cd: dir, stderr_to_stdout: true)
        assert tstatus == 0, tout
    end
  end

  defp compile_zig(dir, zig) do
    case System.find_executable("zig") do
      nil ->
        :ok

      zig_bin ->
        copy = Path.join(dir, "natlit_main.zig")

        File.write!(copy, """
        #{File.read!(zig)}
        pub fn main() void {
            if (natlit() != 100000) {
                @panic("natlit");
            }
        }
        """)

        {out, status} = System.cmd(zig_bin, ["run", copy], cd: dir, stderr_to_stdout: true)
        assert status == 0, out
    end
  end

  defp compile_c(dir, _h, c) do
    cc = System.find_executable("cc") || System.find_executable("gcc")

    if cc do
      File.write!(Path.join(dir, "main.c"), """
      #include "natlit.h"
      int main(void) {
        muro__nat n = natlit();
        if (n != 100000ull) return 1;
        return 0;
      }
      """)

      {out, status} =
        System.cmd(
          cc,
          ["-Wall", "-Wextra", "-Werror", "-std=c11", c, "main.c", "-o", "natlitbin"],
          cd: dir,
          stderr_to_stdout: true
        )

      assert status == 0, out
      {rout, rstatus} = System.cmd(Path.join(dir, "natlitbin"), [], stderr_to_stdout: true)
      assert rstatus == 0, rout
    end
  end

  defp compile_lean(dir, lean) do
    case System.find_executable("lean") do
      nil ->
        :ok

      lean_bin ->
        {out, status} = System.cmd(lean_bin, [lean], cd: dir, stderr_to_stdout: true)
        assert status == 0, out
    end
  end

  defp compile_v(dir) do
    case System.find_executable("v") do
      nil ->
        :ok

      v ->
        File.write!(Path.join(dir, "natlit_test.v"), """
        module natlit

        fn test_natlit() {
        \tassert natlit() == u64(100000)
        }
        """)

        {out, status} =
          System.cmd(v, ["-cc", "gcc", "-prod", "test", "."], cd: dir, stderr_to_stdout: true)

        assert status == 0, out
    end
  end
end
