defmodule Muro.KernelLogicTest do
  use ExUnit.Case, async: false

  @kernels ~w(ksum kprod kmatvec2 ksq kscale kswiglu kprefixes sumBlocks fusedRms rmsSquare rmsScale swiglu)
  @wgsl ~w(ksum.wgsl kprod.wgsl kmatvec2.wgsl ksq.wgsl kscale.wgsl kswiglu.wgsl kprefixes.wgsl kprefixes_add.wgsl sumBlocks.wgsl fusedRms.wgsl rmsSquare.wgsl rmsScale.wgsl swiglu.wgsl)

  test "kernel.muro and the showcase check" do
    assert Muro.check_file("lib/muro/std/kernel.muro") == :ok
    assert Muro.check_file("examples/gpu_kernel_logic.muro") == :ok
  end

  test "the showcase emits one combinator per kernel and naga accepts it" do
    assert {:ok, book} = Muro.Load.file("examples/gpu_kernel_logic.muro")
    by = Map.new(Muro.Emit.Wgsl.kernels(book), &{&1.name, &1})

    for name <- @kernels do
      assert by[name].status == :ok, name
      assert by[name].wgsl =~ "@workgroup_size(64)"
    end

    assert by["ksq"].wgsl =~ "(xs[muro_ix] * xs[muro_ix])"
    assert by["fusedRms"].wgsl =~ "((xs[muro_ix] * xs[muro_ix]) * params.s_inv)"
    assert by["kmatvec2"].wgsl =~ "(col0[muro_ix] * params.s_x0)"
    assert by["kmatvec2"].wgsl =~ "(col1[muro_ix] * params.s_x1)"
    assert by["kswiglu"].wgsl =~ "(gate[muro_ix] * up[muro_ix])"
    assert by["rmsSquare"].wgsl =~ "array<f32>"
    assert by["rmsSquare"].wgsl =~ "(xs[muro_ix] * xs[muro_ix])"
    assert by["rmsScale"].wgsl =~ "bitcast<f32>(params.s_inv)"
    assert by["swiglu"].wgsl =~ "array<f32>"
    assert by["swiglu"].wgsl =~ "(gate[muro_ix] * up[muro_ix])"
    assert by["sumBlocks"].wgsl =~ "var<workgroup> smem"
    assert by["kprefixes"].wgsl_add =~ "op(prefix, element)"

    assert by["kdot"].status == :refused
    assert by["kdot"].reason == "non-scalar body is outside the U32 fragment"
    assert by["krms"].reason == "non-scalar body is outside the U32 fragment"
    assert by["kpipe"].reason == "non-scalar body is outside the U32 fragment"
    assert by["kreduce-aligned"].reason == "non-scalar body is outside the U32 fragment"
    assert by["refSq"].reason == "recursion is outside the U32 fragment"
    assert by["fsq"].reason == "F32 is outside the U32 fragment"
    assert by["sq32"].reason == "not a combinator kernel"
    assert by["as-global"].reason == "not a combinator kernel"
    assert by["view-vec"].reason == "not a combinator kernel"

    dir = Path.join(System.tmp_dir!(), "muro_kernel_naga_#{System.unique_integer([:positive])}")
    assert {:ok, paths} = Muro.emit_wgsl("examples/gpu_kernel_logic.muro", out: dir)
    files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))
    names = Enum.map(files, &Path.basename/1) |> Enum.sort()
    assert names == Enum.sort(@wgsl)

    src = File.read!(Path.join(dir, "src/lib.rs"))
    assert src =~ "pub fn sumBlocks(gpu: &Gpu, xs: &[u32])"
    assert src =~ "pub fn fusedRms(gpu: &Gpu, inv: u32, xs: &[u32])"
    assert src =~ "pub fn kmatvec2(gpu: &Gpu, x0: u32, x1: u32, col0: &[u32], col1: &[u32])"
    assert src =~ "pub fn swiglu(gpu: &Gpu, gate: &[f32], up: &[f32])"
    assert src =~ "// refused kdot: non-scalar body is outside the U32 fragment"

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | files],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end
end
