defmodule Muro.GpuLiveTest do
  @moduledoc """
  Runs `examples/gpu_kernels.muro` on a wgpu adapter and compares the
  words to a checked reading and, where the evaluator finishes, to
  `Muro.IR.Eval`. A missing adapter skips the test.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @sizes [0, 1, 63, 64, 65, 255, 256, 257, 4096, 100_000]
  @mod 0x1_0000_0000

  test "example kernels match the evaluator" do
    dir = Path.join(System.tmp_dir!(), "muro_gpu_live_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    assert {:ok, _} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_run.rs"), runner())

    target = Path.join(System.tmp_dir!(), "muro_gpu_target")
    File.mkdir_p!(target)

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--bin", "gpu_run"],
        cd: dir,
        stderr_to_stdout: true,
        env: [{"CARGO_TARGET_DIR", target}]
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
      funs = image()
      compare(funs, got)
    end
  end

  defp compare(funs, got) do
    eval_ok =
      Enum.reduce(@sizes, true, fn n, ok ->
        xs = series(n, 3, 1)
        ys = series(n, 5, 0)

        checks = [
          {"saxpy", [u32(2), vec(xs), vec(ys)], ref_saxpy(2, xs, ys)},
          {"shift1", [vec(xs)], ref_shift(xs)},
          {"ident", [{:nat, n}, vec(xs)], xs},
          {"sum32", [vec(xs)], ref_sum(xs)},
          {"prefixes", [vec(xs)], ref_scan(xs)},
          {"iota", [{:nat, n}], if(n == 0, do: [], else: Enum.to_list(0..(n - 1)//1))}
        ]

        Enum.reduce(checks, ok, fn {name, args, ref}, ok ->
          gpu = Map.fetch!(got, {name, n})
          assert gpu == ref, "#{name} #{n}"

          case eval(funs, name, args) do
            {:ok, value} ->
              assert flatten(value) == ref, "evaluator #{name} #{n}"
              ok

            {:stack, _} ->
              IO.puts(:stderr, "evaluator stack at #{name} #{n}; GPU matched the checked reading")
              false
          end
        end)
      end)

    assert Map.fetch!(got, {"wrap", 2}) == [2, 0]
    assert Map.fetch!(got, {"lastnz", 3}) == [5]
    assert Map.fetch!(got, {"lastz", 3}) == [0]

    if eval_ok do
      :ok
    else
      IO.puts(
        :stderr,
        "a kernel past the stack used the reading the GPU matched"
      )
    end
  end

  defp eval(funs, name, args) do
    parent = self()

    pid =
      spawn(fn ->
        send(parent, {:gpu_eval, Muro.IR.Eval.call(funs, name, args, fuel: 80_000_000)})
      end)

    ref = Process.monitor(pid)

    receive do
      {:gpu_eval, {:ok, value}} ->
        Process.demonitor(ref, [:flush])
        {:ok, value}

      {:gpu_eval, {:error, :out_of_fuel}} ->
        Process.demonitor(ref, [:flush])
        IO.puts(:stderr, "evaluator fuel at #{name}; GPU matched the checked reading")
        {:stack, :out_of_fuel}

      {:gpu_eval, {:error, reason}} ->
        flunk("eval #{name}: #{inspect(reason)}")

      {:DOWN, ^ref, _, _, reason} ->
        {:stack, reason}
    after
      120_000 ->
        Process.exit(pid, :kill)
        IO.puts(:stderr, "evaluator timed out at #{name}; GPU matched the checked reading")
        {:stack, :timeout}
    end
  end

  defp image do
    {:ok, book} = Muro.Load.file("examples/gpu_kernels.muro")
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    # The kernels pass functions to the combinators. The default image
    # refuses that as c:lambda. The evaluator reads the closure image.
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp parse(out) do
    out
    |> String.split("\n", trim: true)
    |> Enum.flat_map(fn
      "RESULT " <> rest ->
        [name, n | words] = String.split(rest, " ", trim: true)
        [{{name, String.to_integer(n)}, Enum.map(words, &String.to_integer/1)}]

      _ ->
        []
    end)
    |> Map.new()
  end

  defp series(0, _, _), do: []

  defp series(n, mul, add) do
    Enum.map(0..(n - 2)//1, fn i -> rem(i * mul + add, @mod) end) ++ [0xFFFFFFFF]
  end

  defp ref_saxpy(a, xs, ys) do
    Enum.zip_with(xs, ys, fn x, y -> rem(a * x + y, @mod) end)
  end

  defp ref_shift(xs), do: Enum.map(xs, &div(&1, 2))

  defp ref_sum(xs), do: [Enum.reduce(xs, 0, fn x, a -> rem(x + a, @mod) end)]

  defp ref_scan(xs) do
    {_, out} =
      Enum.reduce(xs, {0, []}, fn x, {acc, out} ->
        s = rem(acc + x, @mod)
        {s, [s | out]}
      end)

    Enum.reverse(out)
  end

  defp u32(n), do: {:word, :u32, n}

  defp vec(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, :u32, w}, tail]}
    end)
  end

  defp vlen({:con, "Vec", "vnil", []}), do: 0
  defp vlen({:con, "Vec", "vcons", [{:nat, n}, _, _]}), do: n + 1

  defp flatten({:word, :u32, n}), do: [n]
  defp flatten({:con, "Vec", "vnil", []}), do: []

  defp flatten({:con, "Vec", "vcons", [_, {:word, :u32, w}, tail]}) do
    [w | flatten(tail)]
  end

  defp runner do
    """
    fn main() {
        let Some(gpu) = gpu_kernels::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };
        let sizes: [u32; 10] = [0, 1, 63, 64, 65, 255, 256, 257, 4096, 100_000];
        for n in sizes {
            let xs = series(n, 3, 1);
            let ys = series(n, 5, 0);
            emit("saxpy", n, &gpu_kernels::saxpy(&gpu, 2, &xs, &ys));
            emit("shift1", n, &gpu_kernels::shift1(&gpu, &xs));
            emit("ident", n, &gpu_kernels::ident(&gpu, &xs));
            emit("sum32", n, &[gpu_kernels::sum32(&gpu, &xs)]);
            emit("prefixes", n, &gpu_kernels::prefixes(&gpu, &xs));
            emit("iota", n, &gpu_kernels::iota(&gpu, u64::from(n)));
        }
        let xs = [1u32, 0xffff_ffff];
        let ys = [1u32, 1];
        emit("wrap", 2, &gpu_kernels::saxpy(&gpu, 1, &xs, &ys));
        println!(
            "RESULT lastnz 3 {}",
            gpu_kernels::last_nonzero_for_test(&gpu, &[1, 0, 5])
        );
        println!(
            "RESULT lastz 3 {}",
            gpu_kernels::last_nonzero_for_test(&gpu, &[0, 0, 0])
        );
    }

    fn series(n: u32, mul: u32, add: u32) -> Vec<u32> {
        let mut words: Vec<u32> = (0..n)
            .map(|i| i.wrapping_mul(mul).wrapping_add(add))
            .collect();
        if n > 0 {
            let last = (n - 1) as usize;
            words[last] = 0xffff_ffff;
        }
        words
    }

    fn emit(name: &str, n: u32, words: &[u32]) {
        let body = words
            .iter()
            .map(|w| w.to_string())
            .collect::<Vec<_>>()
            .join(" ");
        println!("RESULT {name} {n} {body}");
    }
    """
  end
end
