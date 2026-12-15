defmodule Muro.TsortGnu do
  @moduledoc false

  # GNU tsort. On macOS the coreutils binary is gtsort. A BSD tsort is not
  # the reference. Another platform may name the GNU binary tsort.
  # Either name is accepted only when --version says GNU coreutils.
  def resolve do
    ["gtsort", "tsort"]
    |> Enum.find_value(fn name ->
      case System.find_executable(name) do
        nil -> nil
        path -> if gnu_coreutils?(path), do: path
      end
    end)
  end

  defp gnu_coreutils?(path) do
    case System.cmd(path, ["--version"], stderr_to_stdout: true, env: [{"LC_ALL", "C"}]) do
      {out, 0} -> String.contains?(out, "GNU coreutils")
      _ -> false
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

    for {name, head} <- [
          {"tsort-perm", "PermAns"},
          {"tsort-ord", "OrdAns"},
          {"tsort-cyc", "CycAns"}
        ] do
      defn = Enum.find(book, &(&1[:name] == name))
      assert %{mode: :evidence, body: body, type: type} = defn, "missing #{name}"
      assert body != nil
      assert type_head(type) == head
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

    assert run(bin, ["--help"], "") == {0, "Usage: tsort [FILE]\n", ""}

    assert run(bin, ["--", "--help"], "") ==
             {1, "", "tsort: --help: No such file or directory\n"}

    nested = Path.join(dir, "subdir")
    File.mkdir_p!(nested)

    assert run(bin, [nested], "") ==
             {1, "", "tsort: #{nested}: read error: Is a directory\n"}

    assert run(bin, [], "a" <> <<0>> <> "b b\n") == {0, "a\nb\n", ""}

    assert run(bin, [], "a" <> <<0>> <> "b\n") ==
             {1, "", "tsort: -: input contains an odd number of tokens\n"}

    assert run_mode(bin, [], "", :closed) == {0, "", ""}

    assert run_mode(bin, [], "a b\n", :closed) ==
             {1, "", "tsort: write error: Bad file descriptor\n"}

    assert run_mode(bin, ["--help"], "", :closed) ==
             {1, "", "tsort: write error: Bad file descriptor\n"}

    if File.exists?("/dev/full") do
      assert run_mode(bin, [], "a b\n", :full) ==
               {1, "", "tsort: write error: No space left on device\n"}
    end
  end

  # The VM ignores SIGPIPE, and a child inherits that. A shell entered that
  # way cannot put the signal back. The launcher sets the default, points
  # standard output at a pipe whose read end is already closed, and execs.
  # Death by signal 13 is reported as 128 + 13. LC_ALL=C matches GNU.
  @tag skip: @gnu_skip
  test "a closed pipe is signal 13 and empty stderr", %{bin: bin} do
    gnu = @gnu
    ours = closed_pipe(bin, [], "a b\n")
    theirs = closed_pipe(gnu, [], "a b\n")
    assert ours == {128 + 13, ""}
    assert theirs == {128 + 13, ""}
  end

  # On a cycle this driver writes nothing to standard output, so a closed
  # pipe does not raise signal 13: it exits 1 and reports the cycle. GNU
  # tsort writes a broken order first, so the same pipe kills it.
  @tag skip: @gnu_skip
  test "a cycle on an open pipe and on a closed pipe", %{bin: bin} do
    gnu = @gnu
    input = "d a\na b\nb c\nc a\n"
    cycle = "tsort: -: input contains a loop:\ntsort: a\ntsort: b\ntsort: c\n"

    assert run(bin, [], input) == {1, "", cycle}
    {gstatus, gout, gerr} = run(gnu, [], input)
    assert gstatus == 1
    gedges = MapSet.new([{"a", "b"}, {"b", "c"}, {"c", "a"}])
    assert valid_cycles?(cycles_of(gerr, gnu, "-"), gedges)
    glines = String.split(gout, "\n", trim: true)
    assert Enum.sort(glines) == ["a", "b", "c", "d"]

    assert closed_pipe(bin, [], input) == {1, cycle}
    assert closed_pipe(gnu, [], input) == {128 + 13, ""}

    # When the cycle is written before any node outside it, GNU reports the
    # cycle before the closed pipe kills it.
    pure = "a b\nb c\nc a\n"
    pure_cycle = "tsort: -: input contains a loop:\ntsort: a\ntsort: b\ntsort: c\n"
    assert run(bin, [], pure) == {1, "", pure_cycle}
    assert closed_pipe(bin, [], pure) == {1, pure_cycle}

    {pstatus, perr} = closed_pipe(gnu, [], pure)
    assert pstatus == 128 + 13
    assert valid_cycles?(cycles_of(perr, gnu, "-"), gedges)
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

    assert normalize(run(bin, [one, two], ""), bin) ==
             normalize(run(gnu, [one, two], ""), gnu)

    assert normalize(run(bin, [missing], ""), bin) ==
             normalize(run(gnu, [missing], ""), gnu)

    nested = Path.join(dir, "subdir")
    File.mkdir_p!(nested)

    assert normalize(run(bin, [nested], ""), bin) ==
             normalize(run(gnu, [nested], ""), gnu)

    nul = "a" <> <<0>> <> "b b\n"
    assert normalize(run(bin, [], nul), bin) == normalize(run(gnu, [], nul), gnu)

    odd_nul = "a" <> <<0>> <> "b\n"

    assert normalize(run(bin, [], odd_nul), bin) ==
             normalize(run(gnu, [], odd_nul), gnu)

    assert normalize(run_mode(bin, [], "", :closed), bin) ==
             normalize(run_mode(gnu, [], "", :closed), gnu)

    assert normalize(run_mode(bin, [], "a b\n", :closed), bin) ==
             normalize(run_mode(gnu, [], "a b\n", :closed), gnu)

    assert normalize(run_mode(bin, ["--help"], "", :closed), bin) ==
             normalize(run_mode(gnu, ["--help"], "", :closed), gnu)

    if File.exists?("/dev/full") do
      assert normalize(run_mode(bin, [], "a b\n", :full), bin) ==
               normalize(run_mode(gnu, [], "a b\n", :full), gnu)
    end
  end

  test "a GNU diagnostic matches with a full path or a basename" do
    full = "/usr/bin/tsort"
    base = "tsort"
    odd = ": -: input contains an odd number of tokens\n"
    assert normalize({1, "", full <> odd}, full) == normalize({1, "", base <> odd}, base)

    cycle = fn prog ->
      "#{prog}: -: input contains a loop:\n#{prog}: a\n#{prog}: b\n"
    end

    {_, _, err} = normalize({1, "", cycle.(full)}, full)
    assert err == elem(normalize({1, "", cycle.(base)}, base), 2)

    assert valid_cycles?(
             cycles_of(err, "PROG", "-"),
             MapSet.new([{"a", "b"}, {"b", "a"}])
           )

    plain = fn prog ->
      "#{prog}: extra operand 'other'\nTry '#{prog} --help' for more information.\n"
    end

    open = <<0x2018::utf8>>
    close = <<0x2019::utf8>>

    curly = fn prog ->
      "#{prog}: extra operand #{open}other#{close}\nTry '#{prog} --help' for more information.\n"
    end

    split = "#{full}: extra operand 'other'\nTry '#{base} --help' for more information.\n"

    base_prefix =
      "#{base}: extra operand 'other'\nTry '#{full} --help' for more information.\n"

    missing = fn prog -> "#{prog}: /tmp/missing: No such file or directory\n" end
    expected = normalize({1, "", plain.(base)}, base)
    assert normalize({1, "", plain.(full)}, full) == expected
    assert normalize({1, "", curly.(full)}, full) == expected
    assert normalize({1, "", split}, full) == expected
    assert normalize({1, "", base_prefix}, full) == expected
    assert normalize({1, "", missing.(full)}, full) == normalize({1, "", missing.(base)}, base)
  end

  defp compare(bin, gnu, input) do
    ours = normalize(run(bin, [], input), bin)
    theirs = normalize(run(gnu, [], input), gnu)
    graph = graph(input)

    case {ours, theirs, graph} do
      {{0, out, ""}, {0, gout, ""}, %{nodes: _, edges: _} = graph} ->
        assert valid_order?(graph, out), "our order is not valid for #{inspect(input)}"
        assert valid_order?(graph, gout), "GNU order is not valid for #{inspect(input)}"

      {{1, "", err}, {1, _gout, gerr}, :odd} ->
        msg = "PROG: -: input contains an odd number of tokens\n"
        assert err == msg
        assert gerr == msg

      {{1, "", err}, {1, _gout, gerr}, %{edges: edges}} ->
        assert valid_cycles?(cycles_of(err, "PROG", "-"), edges),
               "our cycle is not in the input:\n#{err}"

        assert valid_cycles?(cycles_of(gerr, "PROG", "-"), edges),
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

  # The program name may be printed as the invoked path or as its basename.
  # Fold both to PROG, as normalize/2 does, before reading the cycles.
  defp cycles_of(err, prog, file) do
    names =
      [prog, prog_name(prog)]
      |> Enum.uniq()
      |> Enum.sort_by(&byte_size/1, :desc)

    err = strip_prog_lines(err, names)
    prog = "PROG"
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
          <<^prefix::binary-size(^prefix_size), node::binary>> -> node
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

  # error() may print argv[0] in full, or only its basename. The Try line
  # uses one of those two. A UTF-8 locale quotes an operand with U+2018
  # and U+2019. Fold both before comparing. LC_ALL=C on the child keeps
  # the text in English and the quotes ASCII.
  defp normalize({status, out, err}, path) do
    names =
      [path, prog_name(path)]
      |> Enum.uniq()
      |> Enum.sort_by(&byte_size/1, :desc)

    err =
      err
      |> String.replace(<<0x2018::utf8>>, "'")
      |> String.replace(<<0x2019::utf8>>, "'")
      |> strip_prog_lines(names)
      |> strip_try_line(names)

    {status, out, err}
  end

  defp strip_prog_lines(err, names) do
    err
    |> String.split("\n")
    |> Enum.map_join("\n", &strip_prog_line(&1, names))
  end

  defp strip_prog_line(line, names) do
    case Enum.find(names, fn name -> String.starts_with?(line, name <> ": ") end) do
      nil ->
        line

      name ->
        prefix = name <> ": "
        rest = binary_part(line, byte_size(prefix), byte_size(line) - byte_size(prefix))
        "PROG: " <> rest
    end
  end

  defp strip_try_line(err, names) do
    Enum.reduce(names, err, fn name, acc ->
      String.replace(acc, "'" <> name <> " --help'", "'ARGV0 --help'")
    end)
  end

  defp prog_name(path), do: Path.basename(path)

  defp type_head({:pi, _, _, _, body}), do: type_head(body)
  defp type_head({:app, fun, _}), do: type_head(fun)
  defp type_head({:var, name}), do: name

  defp closed_pipe(bin, args, input) do
    python = System.find_executable("python3") || flunk("python3 is not installed")
    id = System.unique_integer([:positive])
    dir = Path.join(System.tmp_dir!(), "muro-tsort-pipe-#{id}")
    File.mkdir_p!(dir)
    inp = Path.join(dir, "in")
    errp = Path.join(dir, "err")
    launcher = Path.join(dir, "closed_pipe.py")
    File.write!(inp, input)

    File.write!(launcher, """
    import os
    import signal
    import sys
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    read, write = os.pipe()
    os.close(read)
    os.dup2(write, 1)
    if write != 1:
        os.close(write)
    os.execv(sys.argv[1], sys.argv[1:])
    """)

    quoted = Enum.map_join([python, launcher, bin | args], " ", &shell_quote/1)
    script = "#{quoted} < #{shell_quote(inp)} 2> #{shell_quote(errp)}"
    {_log, status} = System.cmd("sh", ["-c", script], env: [{"LC_ALL", "C"}])
    result = {status, File.read!(errp)}
    File.rm_rf!(dir)
    result
  end

  defp run(bin, args, input), do: run_mode(bin, args, input, :capture)

  defp run_mode(bin, args, input, mode) do
    id = System.unique_integer([:positive])
    dir = Path.join(System.tmp_dir!(), "muro-tsort-io-#{id}")
    File.mkdir_p!(dir)
    outp = Path.join(dir, "out")
    errp = Path.join(dir, "err")
    inp = Path.join(dir, "in")
    File.write!(inp, input)
    quoted = Enum.map_join([bin | args], " ", &shell_quote/1)

    redir =
      case mode do
        :capture -> "> #{shell_quote(outp)}"
        :closed -> ">&-"
        :full -> ">/dev/full"
      end

    script = "#{quoted} < #{shell_quote(inp)} #{redir} 2> #{shell_quote(errp)}"

    {_log, status} =
      System.cmd("sh", ["-c", script], env: [{"LC_ALL", "C"}])

    out = if mode == :capture, do: File.read!(outp), else: ""
    result = {status, out, File.read!(errp)}
    File.rm_rf!(dir)
    result
  end

  defp shell_quote(text) do
    "'" <> String.replace(to_string(text), "'", "'\\''") <> "'"
  end
end
