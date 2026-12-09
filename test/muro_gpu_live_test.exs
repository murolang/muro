defmodule Muro.GpuLiveTest do
  @moduledoc """
  Runs `examples/gpu_kernels.muro` on a wgpu adapter and compares the
  words to a checked reading and, on the eval matrix, to `Muro.IR.Eval`.
  A missing adapter skips the test.

  `@fuel_allowlist` is the exact set of `{kernel, size}` pairs whose
  evaluator run is out of fuel. A disagreement, a stack crash, or a
  timeout fails. Lengths in `@reference_only` are compared with the
  reading only: the combinators recurse in a non-tail position, and a
  stack crash is not fuel.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @sizes [0, 1, 63, 64, 65, 255, 256, 257, 4096, 100_000]
  @eval_sizes [0, 1, 63, 64, 65, 255, 256, 257]
  @reference_only [4096, 100_000]
  @probe_sizes [0, 1, 3, 64, 65]
  @nz_sizes [0, 1, 3, 63, 64, 65, 127, 128, 129, 192, 255, 256, 257, 4096, 4097, 8192]
  @nz_eval [0, 1, 3, 63, 64, 65]
  # Filled from a real evaluator run. Empty means every eval matrix pair finishes.
  @fuel_allowlist []
  @mod 0x1_0000_0000
  @byte 256

  test "example kernels match the evaluator" do
    dir = Path.join(System.tmp_dir!(), "muro_gpu_live_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    assert {:ok, _} = Muro.emit_wgsl("examples/gpu_kernels.muro", out: dir)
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
      funs = image()
      compare(funs, got)
    end
  end

  defp compare(funs, got) do
    oof =
      []
      |> check_matrix(funs, got, @sizes, &base_checks/1)
      |> check_matrix(funs, got, @probe_sizes, &probe_checks/1)
      |> check_bytes(funs, got)
      |> check_nz(funs, got)

    assert Map.fetch!(got, {"wrap", 2}) == [2, 0]
    assert Map.fetch!(got, {"lastz", 3}) == [0]
    assert Map.fetch!(got, {"classic", 3}) == [5]
    assert Enum.sort(oof) == Enum.sort(@fuel_allowlist)

    for {name, n} <- @fuel_allowlist do
      assert n not in @reference_only, "allowlist pair #{name} #{n} is reference-only"
    end
  end

  defp check_matrix(oof, funs, got, sizes, checks_of) do
    Enum.reduce(sizes, oof, fn n, oof ->
      Enum.reduce(checks_of.(n), oof, fn {name, args, ref, eval?}, oof ->
        gpu = Map.fetch!(got, {name, n})
        assert gpu == ref, "#{name} #{n}: gpu #{inspect(gpu)} ref #{inspect(ref)}"
        if eval?, do: check_eval(oof, funs, name, n, args, ref), else: oof
      end)
    end)
  end

  # A function call, so an empty allowlist is not the literal `in []`
  # that Elixir warns is always false.
  defp allowlisted?(name, n) do
    Enum.any?(@fuel_allowlist, fn pair -> pair == {name, n} end)
  end

  defp check_eval(oof, funs, name, n, args, ref) do
    case eval(funs, name, args) do
      {:ok, value} ->
        assert flatten(value) == ref, "evaluator #{name} #{n}"

        if allowlisted?(name, n) do
          flunk("allowlist pair #{name} #{n} finished")
        end

        oof

      {:fuel, _} ->
        assert allowlisted?(name, n), "out of fuel at #{name} #{n} is not allowlisted"
        [{name, n} | oof]

      {:stack, reason} ->
        flunk("evaluator stack at #{name} #{n}: #{inspect(reason)}")

      {:timeout, _} ->
        flunk("evaluator timed out at #{name} #{n}")
    end
  end

  defp base_checks(n) do
    xs = series(n, 3, 1)
    ys = series(n, 5, 0)
    eval? = n in @eval_sizes

    [
      {"saxpy", [u32(2), vec(xs), vec(ys)], ref_saxpy(2, xs, ys), eval?},
      {"shift1", [vec(xs)], ref_shift(xs), eval?},
      {"ident", [{:nat, n}, vec(xs)], xs, eval?},
      {"sum32", [vec(xs)], ref_sum(xs), eval?},
      {"prefixes", [vec(xs)], ref_scan(xs), eval?},
      {"iota", [{:nat, n}], if(n == 0, do: [], else: Enum.to_list(0..(n - 1)//1)), eval?}
    ]
  end

  defp probe_checks(n) do
    xs = series(n, 3, 1)
    bytes = Enum.map(xs, &rem(&1, @byte))

    checks = [
      {"capMap", [u32(9), vec(xs)], List.duplicate(9, n), true},
      {"capLet", [u32(9), vec(xs)], List.duplicate(9, n), true},
      {"capFree", [u32(9), vec(xs)], List.duplicate(7, n), true},
      {"capFreeAdd", [u32(9), vec(xs)], Enum.map(xs, &rem(&1 + 16, @mod)), true},
      {"capReduce", [vec(xs)], ref_sum(xs), true},
      {"capScan", [vec(xs)], ref_scan(xs), true},
      {"inc8", [vec8(bytes)], Enum.map(bytes, &rem(&1 + 1, @byte)), true},
      {"mapShr", [vec(xs)], xs, true},
      {"mapShl", [vec(xs)], xs, true},
      {"sumShr", [vec(xs)], ref_sum(xs), true},
      {"prefixesShr", [vec(xs)], ref_scan(xs), true},
      {"sumShl", [vec(xs)], ref_sum(xs), true},
      {"prefixesShl", [vec(xs)], ref_scan(xs), true},
      {"mapShr8", [vec8(bytes)], bytes, true},
      {"prod32", [vec(xs)], ref_prod(xs), true},
      {"mask32", [vec(xs)], ref_and(xs), true}
    ]

    if n == 0, do: checks, else: [{"capGather", [{:nat, n - 1}, vec(xs)], xs, true} | checks]
  end

  defp check_bytes(oof, funs, got) do
    two = [200, 200]
    eighty = List.duplicate(200, 80)

    cases = [
      {"sum8", 2, [vec8(two)], [144]},
      {"prefixes8", 2, [vec8(two)], [200, 144]},
      {"sum8", 80, [vec8(eighty)], [128]},
      {"prefixes8", 80, [vec8(eighty)], ref_scan8(eighty)}
    ]

    Enum.reduce(cases, oof, fn {name, n, args, ref}, oof ->
      assert Map.fetch!(got, {name, n}) == ref
      check_eval(oof, funs, name, n, args, ref)
    end)
  end

  defp check_nz(oof, funs, got) do
    Enum.reduce(@nz_sizes, oof, fn n, oof ->
      xs = nz_series(n)

      assert Map.fetch!(got, {"lastnz", n}) == [foldr_nz(xs)]
      assert Map.fetch!(got, {"lastscan", n}) == scan_nz(xs)

      if n in @nz_eval do
        oof
        |> check_eval(funs, "foldnz", n, [vec(xs)], [foldr_nz(xs)])
        |> check_eval(funs, "scannz", n, [vec(xs)], scan_nz(xs))
      else
        oof
      end
    end)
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
        {:fuel, :out_of_fuel}

      {:gpu_eval, {:error, reason}} ->
        flunk("eval #{name}: #{inspect(reason)}")

      {:DOWN, ^ref, _, _, reason} ->
        {:stack, reason}
    after
      120_000 ->
        Process.exit(pid, :kill)
        {:timeout, :timeout}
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

  defp ref_prod(xs), do: [Enum.reduce(xs, 1, fn x, a -> rem(x * a, @mod) end)]

  defp ref_and([]), do: [4_294_967_295]
  defp ref_and(xs), do: [Enum.reduce(xs, &Bitwise.band/2)]

  defp ref_scan8(xs) do
    {_, out} =
      Enum.reduce(xs, {0, []}, fn x, {acc, out} ->
        s = rem(acc + x, @byte)
        {s, [s | out]}
      end)

    Enum.reverse(out)
  end

  defp ref_scan(xs) do
    {_, out} =
      Enum.reduce(xs, {0, []}, fn x, {acc, out} ->
        s = rem(acc + x, @mod)
        {s, [s | out]}
      end)

    Enum.reverse(out)
  end

  defp u32(n), do: {:word, :u32, n}

  defp vec(words), do: vec_kind(words, :u32)
  defp vec8(words), do: vec_kind(words, :u8)

  defp vec_kind(words, kind) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:word, kind, w}, tail]}
    end)
  end

  defp vlen({:con, "Vec", "vnil", []}), do: 0
  defp vlen({:con, "Vec", "vcons", [{:nat, n}, _, _]}), do: n + 1

  defp flatten({:word, _, n}), do: [n]
  defp flatten({:con, "Vec", "vnil", []}), do: []

  defp flatten({:con, "Vec", "vcons", [_, {:word, _, w}, tail]}) do
    [w | flatten(tail)]
  end

  defp nz_series(0), do: []

  defp nz_series(n) do
    Enum.map(0..(n - 1)//1, fn i ->
      cond do
        i == 0 -> 0
        rem(i, 5) == 0 -> i
        rem(i, 2) == 0 -> 0
        true -> rem(i, 97) + 1
      end
    end)
  end

  defp op_nz(_left, right) when right != 0, do: right
  defp op_nz(left, _right), do: left

  defp foldr_nz(xs), do: Enum.reduce(Enum.reverse(xs), 0, &op_nz/2)

  defp scan_nz([]), do: []
  defp scan_nz(xs), do: Enum.scan(xs, 0, fn x, acc -> op_nz(acc, x) end)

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
            emit("saxpy", n, &gpu_kernels::saxpy(&gpu, 2, &xs, &ys).expect("saxpy"));
            emit("shift1", n, &gpu_kernels::shift1(&gpu, &xs).expect("shift1"));
            emit("ident", n, &gpu_kernels::ident(&gpu, &xs).expect("ident"));
            emit("sum32", n, &[gpu_kernels::sum32(&gpu, &xs).expect("sum32")]);
            emit("prefixes", n, &gpu_kernels::prefixes(&gpu, &xs).expect("prefixes"));
            emit("iota", n, &gpu_kernels::iota(&gpu, u64::from(n)).expect("iota"));
        }
        let probes: [u32; 5] = [0, 1, 3, 64, 65];
        for n in probes {
            let xs = series(n, 3, 1);
            let bytes = masked(&xs);
            emit("capMap", n, &gpu_kernels::capMap(&gpu, 9, &xs).expect("capMap"));
            emit("capLet", n, &gpu_kernels::capLet(&gpu, 9, &xs).expect("capLet"));
            emit("capFree", n, &gpu_kernels::capFree(&gpu, 9, &xs).expect("capFree"));
            emit("capFreeAdd", n, &gpu_kernels::capFreeAdd(&gpu, 9, &xs).expect("capFreeAdd"));
            if n > 0 {
                emit("capGather", n, &gpu_kernels::capGather(&gpu, &xs).expect("capGather"));
            }
            emit("capReduce", n, &[gpu_kernels::capReduce(&gpu, &xs).expect("capReduce")]);
            emit("capScan", n, &gpu_kernels::capScan(&gpu, &xs).expect("capScan"));
            emit("inc8", n, &gpu_kernels::inc8(&gpu, &bytes).expect("inc8"));
            emit("mapShr", n, &gpu_kernels::mapShr(&gpu, &xs).expect("mapShr"));
            emit("mapShl", n, &gpu_kernels::mapShl(&gpu, &xs).expect("mapShl"));
            emit("sumShr", n, &[gpu_kernels::sumShr(&gpu, &xs).expect("sumShr")]);
            emit("prefixesShr", n, &gpu_kernels::prefixesShr(&gpu, &xs).expect("prefixesShr"));
            emit("sumShl", n, &[gpu_kernels::sumShl(&gpu, &xs).expect("sumShl")]);
            emit("prefixesShl", n, &gpu_kernels::prefixesShl(&gpu, &xs).expect("prefixesShl"));
            emit("mapShr8", n, &gpu_kernels::mapShr8(&gpu, &bytes).expect("mapShr8"));
            emit("prod32", n, &[gpu_kernels::prod32(&gpu, &xs).expect("prod32")]);
            emit("mask32", n, &[gpu_kernels::mask32(&gpu, &xs).expect("mask32")]);
        }
        let two = [200u32, 200];
        emit("sum8", 2, &[gpu_kernels::sum8(&gpu, &two).expect("sum8")]);
        emit("prefixes8", 2, &gpu_kernels::prefixes8(&gpu, &two).expect("prefixes8"));
        let eighty = vec![200u32; 80];
        emit("sum8", 80, &[gpu_kernels::sum8(&gpu, &eighty).expect("sum8")]);
        emit("prefixes8", 80, &gpu_kernels::prefixes8(&gpu, &eighty).expect("prefixes8"));
        let nz_sizes: [u32; 16] = [
            0, 1, 3, 63, 64, 65, 127, 128, 129, 192, 255, 256, 257, 4096, 4097, 8192,
        ];
        for n in nz_sizes {
            let xs = nz_series(n);
            emit(
                "lastnz",
                n,
                &[gpu_kernels::last_nonzero_for_test(&gpu, &xs).expect("lastnz")],
            );
            emit(
                "lastscan",
                n,
                &gpu_kernels::last_nonzero_scan_for_test(&gpu, &xs).expect("lastscan"),
            );
        }
        let xs = [1u32, 0xffff_ffff];
        let ys = [1u32, 1];
        emit("wrap", 2, &gpu_kernels::saxpy(&gpu, 1, &xs, &ys).expect("wrap"));
        emit(
            "classic",
            3,
            &[gpu_kernels::last_nonzero_for_test(&gpu, &[1, 0, 5]).expect("classic")],
        );
        emit(
            "lastz",
            3,
            &[gpu_kernels::last_nonzero_for_test(&gpu, &[0, 0, 0]).expect("lastz")],
        );
    }

    fn masked(xs: &[u32]) -> Vec<u32> {
        xs.iter().map(|w| w & 255).collect()
    }

    fn nz_series(n: u32) -> Vec<u32> {
        (0..n)
            .map(|i| {
                if i == 0 {
                    0
                } else if i % 5 == 0 {
                    i
                } else if i % 2 == 0 {
                    0
                } else {
                    (i % 97) + 1
                }
            })
            .collect()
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
