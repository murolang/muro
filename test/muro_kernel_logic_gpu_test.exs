defmodule Muro.KernelLogicGpuTest do
  @moduledoc """
  Dispatches the kernels of `examples/gpu_kernel_logic.muro` on a wgpu
  adapter. Lengths 0, 2, 64, and 65. The U32 results are the wrapping
  sequential reading. The F32 results are `Muro.F32` on those same
  integers. A missing adapter skips the test.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @sizes [0, 2, 64, 65]
  @mod 0x1_0000_0000

  test "kernel-logic shaders match the sequential reading" do
    dir = Path.join(System.tmp_dir!(), "muro_kernel_gpu_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    assert {:ok, _} = Muro.emit_wgsl("examples/gpu_kernel_logic.muro", out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_run.rs"), runner())

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--bin", "gpu_run"],
        cd: dir,
        stderr_to_stdout: true,
        env: System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out

      for line <- String.split(out, "\n", trim: true),
          String.starts_with?(line, "adapter: ") or String.starts_with?(line, "device_type: ") or
            String.starts_with?(line, "backend: ") do
        IO.puts(line)
      end

      got = parse(out)

      for n <- @sizes do
        xs = series(n, 1)
        ys = series(n, 2)
        assert got[{"ksq", n}] == Enum.map(xs, &mul(&1, &1))
        assert got[{"kscale", n}] == Enum.map(xs, &mul(2, &1))
        assert got[{"fusedRms", n}] == Enum.map(xs, &mul(2, mul(&1, &1)))
        assert got[{"kprod", n}] == Enum.zip_with(xs, ys, &mul/2)
        assert got[{"kswiglu", n}] == Enum.zip_with(xs, ys, &mul/2)
        assert got[{"kprefixes", n}] == scan(xs)
        assert got[{"ksum", n}] == [sum(xs)]
        assert got[{"sumBlocks", n}] == [sum(xs)]

        xf = Enum.map(xs, &f32_of/1)
        yf = Enum.map(ys, &f32_of/1)
        two = f32_of(2)
        squares = Enum.map(xf, &Muro.F32.mul(&1, &1))
        assert got[{"rmsSquare", n}] == squares
        assert got[{"rmsScale", n}] == Enum.map(xf, &Muro.F32.mul(&1, two))
        assert got[{"swiglu", n}] == Enum.zip_with(xf, yf, &Muro.F32.mul/2)
      end

      assert got[{"kmatvec2", 2}] == [11, 14]
    end
  end

  defp series(0, _start), do: []
  defp series(n, start), do: Enum.map(0..(n - 1), &(&1 + start))

  defp mul(a, b), do: Bitwise.band(a * b, @mod - 1)

  defp sum(xs), do: Enum.reduce(xs, 0, fn x, a -> Bitwise.band(a + x, @mod - 1) end)

  defp scan(xs) do
    {_, out} =
      Enum.reduce(xs, {0, []}, fn x, {acc, out} ->
        acc = Bitwise.band(acc + x, @mod - 1)
        {acc, [acc | out]}
      end)

    Enum.reverse(out)
  end

  defp f32_of(i) do
    <<bits::unsigned-32-native>> = <<i * 1.0::float-32-native>>
    bits
  end

  defp parse(out) do
    ~r/^RESULT (\S+) (\d+) ?(.*)$/m
    |> Regex.scan(out)
    |> Map.new(fn [_, name, n, body] ->
      words =
        body
        |> String.split(" ", trim: true)
        |> Enum.map(&String.to_integer/1)

      {{name, String.to_integer(n)}, words}
    end)
  end

  defp runner do
    """
    fn main() {
        let Some(gpu) = gpu_kernel_logic::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };
        println!("{}", gpu.report());
        let sizes: [u32; 4] = [0, 2, 64, 65];
        for n in sizes {
            let xs = series(n, 1);
            let ys = series(n, 2);
            emit("ksq", n, &gpu_kernel_logic::ksq(&gpu, &xs).expect("ksq"));
            emit("kscale", n, &gpu_kernel_logic::kscale(&gpu, 2, &xs).expect("kscale"));
            emit("fusedRms", n, &gpu_kernel_logic::fusedRms(&gpu, 2, &xs).expect("fusedRms"));
            emit("kprod", n, &gpu_kernel_logic::kprod(&gpu, &xs, &ys).expect("kprod"));
            emit("kswiglu", n, &gpu_kernel_logic::kswiglu(&gpu, &xs, &ys).expect("kswiglu"));
            emit("kprefixes", n, &gpu_kernel_logic::kprefixes(&gpu, &xs).expect("kprefixes"));
            emit("ksum", n, &[gpu_kernel_logic::ksum(&gpu, &xs).expect("ksum")]);
            emit("sumBlocks", n, &[gpu_kernel_logic::sumBlocks(&gpu, &xs).expect("sumBlocks")]);
            let xf: Vec<f32> = xs.iter().map(|v| *v as f32).collect();
            let yf: Vec<f32> = ys.iter().map(|v| *v as f32).collect();
            emit_f("rmsSquare", n, &gpu_kernel_logic::rmsSquare(&gpu, &xf).expect("rmsSquare"));
            emit_f("rmsScale", n, &gpu_kernel_logic::rmsScale(&gpu, 2.0, &xf).expect("rmsScale"));
            emit_f("swiglu", n, &gpu_kernel_logic::swiglu(&gpu, &xf, &yf).expect("swiglu"));
        }
        let col0 = [3u32, 4];
        let col1 = [5u32, 6];
        emit(
            "kmatvec2",
            2,
            &gpu_kernel_logic::kmatvec2(&gpu, 2, 1, &col0, &col1).expect("kmatvec2"),
        );
    }

    fn series(n: u32, start: u32) -> Vec<u32> {
        (0..n).map(|i| start + i).collect()
    }

    fn emit(name: &str, n: u32, words: &[u32]) {
        let body = words.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(" ");
        println!("RESULT {name} {n} {body}");
    }

    fn emit_f(name: &str, n: u32, words: &[f32]) {
        let body = words.iter().map(|w| w.to_bits().to_string()).collect::<Vec<_>>().join(" ");
        println!("RESULT {name} {n} {body}");
    }
    """
  end
end
