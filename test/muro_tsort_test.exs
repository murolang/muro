defmodule Muro.TsortGnu do
  @moduledoc false

  # GNU tsort. On macOS the coreutils binary is gtsort. A BSD tsort is not
  # the reference. Another platform may name the GNU binary tsort.
  def resolve do
    cond do
      path = System.find_executable("gtsort") ->
        path

      path = System.find_executable("tsort") ->
        case System.cmd(path, ["--version"], stderr_to_stdout: true) do
          {out, 0} ->
            if String.contains?(out, "GNU coreutils"), do: path, else: nil

          _ ->
            nil
        end

      true ->
        nil
    end
  end
end

defmodule Muro.TsortTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @gnu Muro.TsortGnu.resolve()
  @gnu_skip if(is_nil(@gnu), do: "GNU tsort is not installed", else: false)

  setup_all do
    dir = Path.join(System.tmp_dir!(), "muro-tsort-#{System.unique_integer([:positive])}")
    book = Path.join(dir, "book")
    crate = Path.join(dir, "cli")
    File.mkdir_p!(book)
    File.mkdir_p!(Path.join(crate, "src"))
    File.cp!("examples/tsort.muro", Path.join(book, "tsort.muro"))
    File.cp!("examples/tsort_cli/Cargo.toml", Path.join(crate, "Cargo.toml"))

    assert {:ok, [rs]} = Muro.emit_rust(Path.join(book, "tsort.muro"))

    generated = File.read!(rs)
    driver = File.read!("examples/tsort_cli/driver.rs")
    File.write!(Path.join(crate, "src/main.rs"), generated <> "\n" <> driver)

    cargo = System.find_executable("cargo") || flunk("cargo is not installed")

    {out, status} =
      System.cmd(
        cargo,
        ["build", "--quiet", "--offline", "--manifest-path", Path.join(crate, "Cargo.toml")],
        stderr_to_stdout: true,
        env: [{"CARGO_TARGET_DIR", Path.join(crate, "target")}]
      )

    assert status == 0, out
    bin = Path.join(crate, "target/debug/tsort")
    assert File.regular?(bin)
    on_exit(fn -> File.rm_rf!(dir) end)
    %{bin: bin}
  end

  test "tsort.muro checks, and the three claims are evidence" do
    assert {:ok, book} = Muro.Parser.parse(File.read!("examples/tsort.muro"))
    refute Enum.any?(book, &(&1[:kind] == :axiom))

    for name <- ["tsort-perm", "tsort-ord", "tsort-cyc"] do
      defn = Enum.find(book, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name}"
      assert body != nil
    end

    assert Muro.check_file("examples/tsort.muro") == :ok
  end

  test "the Rust driver matches the small inputs", %{bin: bin} do
    assert run(bin, [], "") == {0, "", ""}
    assert run(bin, ["-"], "a a\n") == {0, "a\n", ""}
    assert run(bin, [], "a b\nb c\n") == {0, "a\nb\nc\n", ""}
    assert run(bin, [], "a b\na b\n") == {0, "a\nb\n", ""}
    assert run(bin, [], "a a\nb b\n") == {0, "a\nb\n", ""}
    assert run(bin, [], "a\tb\n  c   d\n") == {0, "a\nb\nc\nd\n", ""}
    assert run(bin, [], "a\rb b\n") == {0, "a\rb\nb\n", ""}

    assert run(bin, [], "a b\nb a\n") ==
             {1, "", "tsort: -: input contains a loop:\ntsort: a\ntsort: b\n"}

    assert run(bin, [], "a\n") ==
             {1, "", "tsort: -: input contains an odd number of tokens\n"}

    assert run(bin, [], "a\vb\n") ==
             {1, "", "tsort: -: input contains an odd number of tokens\n"}

    dir = Path.join(System.tmp_dir!(), "muro-tsort-file-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "chain")
    File.write!(path, "a b\nb c\n")
    assert run(bin, [path], "") == {0, "a\nb\nc\n", ""}

    extra = Path.join(dir, "other")
    File.write!(extra, "")

    assert run(bin, [path, extra], "") ==
             {1, "",
              "tsort: extra operand '#{extra}'\nTry '#{bin} --help' for more information.\n"}

    missing = Path.join(dir, "missing")

    assert run(bin, [missing], "") ==
             {1, "", "tsort: #{missing}: No such file or directory\n"}
  end

  @tag skip: @gnu_skip
  test "output agrees with GNU tsort on validity and diagnostics", %{bin: bin} do
    gnu = @gnu
    :rand.seed(:exsss, {512, 1, 2})

    compare(bin, gnu, "")
    compare(bin, gnu, "a a\n")
    compare(bin, gnu, "a a\nb b\n")
    compare(bin, gnu, "a b\na b\n")
    compare(bin, gnu, "a b\nb c\n")
    compare(bin, gnu, "a\tb\n  c   d\n")
    compare(bin, gnu, "a\rb b\n")
    compare(bin, gnu, "a b\nb a\n")
    compare(bin, gnu, "a b\nb c\nc a\nd d\n")
    compare(bin, gnu, "a\n")
    compare(bin, gnu, "a b c")
    compare(bin, gnu, "a\vb\n")

    for n <- 1..8 do
      compare(bin, gnu, dag_input(n))
    end

    for n <- 2..6 do
      compare(bin, gnu, cycle_input(n))
    end

    dir = Path.join(System.tmp_dir!(), "muro-tsort-gnu-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    one = Path.join(dir, "one")
    two = Path.join(dir, "two")
    File.write!(one, "a b\n")
    File.write!(two, "")
    missing = Path.join(dir, "missing")

    assert normalize(run(bin, [one, two], ""), "tsort", bin) ==
             normalize(run(gnu, [one, two], ""), prog_name(gnu), gnu)

    assert normalize(run(bin, [missing], ""), "tsort", bin) ==
             normalize(run(gnu, [missing], ""), prog_name(gnu), gnu)
  end

  defp compare(bin, gnu, input) do
    ours = run(bin, [], input)
    theirs = run(gnu, [], input)
    graph = graph(input)

    case {ours, theirs, graph} do
      {{0, out, ""}, {0, gout, ""}, %{nodes: _, edges: _} = graph} ->
        assert valid_order?(graph, out), "our order is not valid for #{inspect(input)}"
        assert valid_order?(graph, gout), "GNU order is not valid for #{inspect(input)}"

      {{1, "", err}, {1, _gout, gerr}, :odd} ->
        assert err == "tsort: -: input contains an odd number of tokens\n"
        assert gerr == "#{prog_name(gnu)}: -: input contains an odd number of tokens\n"

      {{1, "", err}, {1, _gout, gerr}, %{edges: edges}} ->
        assert valid_cycles?(cycles_of(err, "tsort", "-"), edges),
               "our cycle is not in the input:\n#{err}"

        assert valid_cycles?(cycles_of(gerr, prog_name(gnu), "-"), edges),
               "GNU cycle is not in the input:\n#{gerr}"

      other ->
        flunk("disagreement on #{inspect(input)}: #{inspect(other, limit: 20)}")
    end
  end

  defp dag_input(n) do
    nodes = for i <- 0..(n - 1), do: "d#{n}x#{i}"
    order = Enum.shuffle(nodes)

    forward =
      for {a, i} <- Enum.with_index(order),
          {b, j} <- Enum.with_index(order),
          i < j,
          do: {a, b}

    chosen = Enum.take_random(forward, min(n, length(forward)))
    dups = Enum.take(chosen, min(2, length(chosen)))
    selfs = [{hd(order), hd(order)}]
    spell(chosen ++ dups ++ selfs)
  end

  defp cycle_input(n) do
    nodes = for i <- 0..(n - 1), do: "c#{n}x#{i}"
    cycle = Enum.zip(nodes, tl(nodes) ++ [hd(nodes)])
    dups = Enum.take(cycle, 1)
    selfs = [{hd(nodes), hd(nodes)}]
    spell(cycle ++ dups ++ selfs)
  end

  defp spell(pairs) do
    pairs
    |> Enum.map(fn {a, b} -> "#{a} #{b}\n" end)
    |> Enum.join()
  end

  defp graph(input) do
    toks = tokens(input)

    if rem(length(toks), 2) == 1 do
      :odd
    else
      pairs = Enum.chunk_every(toks, 2)
      edges = for [a, b] <- pairs, a != b, into: MapSet.new(), do: {a, b}
      %{nodes: Enum.uniq(toks), edges: edges}
    end
  end

  defp tokens(bin) do
    bin
    |> :binary.split([<<32>>, <<9>>, <<10>>], [:global])
    |> Enum.reject(&(&1 == ""))
  end

  defp valid_order?(%{nodes: nodes, edges: edges}, stdout) do
    lines = lines(stdout)
    idx = Map.new(Enum.with_index(lines))

    length(lines) == length(nodes) and
      MapSet.new(lines) == MapSet.new(nodes) and
      Enum.all?(edges, fn {a, b} -> Map.fetch!(idx, a) < Map.fetch!(idx, b) end)
  end

  defp valid_cycles?(cycles, edges) when is_list(cycles) and cycles != [] do
    Enum.all?(cycles, &valid_cycle?(&1, edges))
  end

  defp valid_cycles?(_, _), do: false

  defp valid_cycle?(nodes, edges) do
    nodes != [] and
      Enum.all?(Enum.zip(nodes, tl(nodes) ++ [hd(nodes)]), fn {a, b} ->
        MapSet.member?(edges, {a, b})
      end)
  end

  defp cycles_of(err, prog, file) do
    header = "#{prog}: #{file}: input contains a loop:"
    prefix = "#{prog}: "
    walk_loops(lines(err), header, prefix, [])
  end

  defp walk_loops([], _header, _prefix, acc), do: Enum.reverse(acc)

  defp walk_loops([header | rest], header, prefix, acc) do
    {raw, rest} = Enum.split_while(rest, fn line -> line != header end)

    nodes =
      Enum.map(raw, fn line ->
        prefix_size = byte_size(prefix)

        case line do
          <<^prefix::binary-size(prefix_size), node::binary>> -> node
          _ -> :bad
        end
      end)

    if Enum.any?(nodes, &(&1 == :bad)) do
      :bad
    else
      walk_loops(rest, header, prefix, [nodes | acc])
    end
  end

  defp walk_loops(_rest, _header, _prefix, _acc), do: :bad

  defp lines(bin) do
    parts = :binary.split(bin, "\n", [:global])

    case List.last(parts) do
      "" -> Enum.drop(parts, -1)
      _ -> parts
    end
  end

  defp normalize({status, out, err}, prog, argv0) do
    err =
      err
      |> String.replace(prog <> ":", "PROG:")
      |> String.replace("'" <> argv0 <> " --help'", "'ARGV0 --help'")

    {status, out, err}
  end

  defp prog_name(path), do: Path.basename(path)

  defp run(bin, args, input) do
    id = System.unique_integer([:positive])
    dir = Path.join(System.tmp_dir!(), "muro-tsort-io-#{id}")
    File.mkdir_p!(dir)
    outp = Path.join(dir, "out")
    errp = Path.join(dir, "err")
    inp = Path.join(dir, "in")
    File.write!(inp, input)
    quoted = Enum.map_join([bin | args], " ", &shell_quote/1)
    script = "#{quoted} < #{shell_quote(inp)} > #{shell_quote(outp)} 2> #{shell_quote(errp)}"
    {_log, status} = System.cmd("sh", ["-c", script])
    result = {status, File.read!(outp), File.read!(errp)}
    File.rm_rf!(dir)
    result
  end

  defp shell_quote(text) do
    "'" <> String.replace(to_string(text), "'", "'\\''") <> "'"
  end
end
