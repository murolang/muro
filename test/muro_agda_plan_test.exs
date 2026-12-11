defmodule Muro.AgdaPlanTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 120_000

  @script "scripts/agda_plan.py"

  test "make agda with no -j is the serial recipes" do
    root = File.cwd!()
    serial = make!(root, ["-n", "agda"])
    safe = make!(root, ["-n", "agda-safe"])
    all = make!(root, ["-n", "agda-all"])

    assert String.trim_trailing(serial) ==
             String.trim_trailing(safe) <> "\n" <> String.trim_trailing(all)

    lines = non_empty(serial)
    entries = non_empty(plan!(root, "entries"))
    assert length(lines) == 91
    assert length(entries) == 91
    assert hd(entries) == "agda/Muro/IR.agda"
    assert List.last(entries) == "agda/Muro.agda"
    assert "agda/Muro/Soundness.agda" in entries

    Enum.zip(lines, entries)
    |> Enum.each(fn {line, path} ->
      assert String.ends_with?(line, "--safe " <> path)
      assert line =~ "--no-libraries"
      assert line =~ "--without-K"
      refute line =~ "agda-unit-"
    end)
  end

  test "make -n -j checks every module with the serial flags" do
    root = File.cwd!()
    serial_line = make!(root, ["-n", "agda"]) |> non_empty() |> hd()
    prefix = String.replace_suffix(serial_line, "agda/Muro/IR.agda", "")
    parallel = make!(root, ["-n", "-j2", "agda"]) |> non_empty()
    files = agda_files(root)

    assert length(parallel) == length(files)

    paths =
      Enum.map(parallel, fn line ->
        assert String.starts_with?(line, prefix)
        String.replace_prefix(line, prefix, "")
      end)

    assert Enum.sort(paths) == Enum.sort(files)
    assert "agda/Muro/Soundness.agda" in paths
    assert "agda/Muro/Own/Share.agda" in paths
  end

  test "the Soundness development is one chain and other modules are not" do
    root = File.cwd!()
    heavy = non_empty(plan!(root, "heavy"))
    files = agda_files(root)

    on_disk =
      files
      |> Enum.filter(fn path ->
        path == "agda/Muro/Soundness.agda" or
          String.starts_with?(path, "agda/Muro/Soundness/")
      end)
      |> Enum.sort()

    assert Enum.sort(heavy) == on_disk
    assert "agda/Muro/Soundness.agda" in heavy
    assert "agda/Muro/Soundness/Views.agda" in heavy

    {goals, prereqs, recipes} = parse_rules(plan!(root, "rules"))
    assert goals == Enum.map(non_empty(plan!(root, "entries")), &target_name/1)
    assert_chain(heavy, prereqs)

    assert Enum.any?(files, fn left ->
             Enum.any?(files, fn right ->
               left < right and not heavy?(left) and not heavy?(right) and
                 incomparable?(left, right, prereqs)
             end)
           end)

    Enum.each(recipes, fn {target, recipe} ->
      assert recipe == "$(AGDA) $(AFLAGS) --safe " <> target_path(target)
    end)

    assert map_size(recipes) == length(files)
  end

  test "make -j fails when a module fails" do
    root = File.cwd!()

    {out, status} =
      System.cmd("make", ["-j2", "agda", "AGDA=/bin/false"], cd: root, stderr_to_stdout: true)

    assert status != 0
    assert out =~ "--safe "
    assert out =~ "--without-K"
    assert out =~ "agda/"
  end

  test "a module the recipes do not reach is refused" do
    dir = fixture()
    write_module(dir, "agda/Muro/A.agda", [])
    write_module(dir, "agda/Muro/LeftOut.agda", [])
    write_entries(dir, ["agda/Muro/A.agda"])

    {out, status} = plan(dir, "check")
    assert status != 0
    assert out =~ "agda/Muro/LeftOut.agda"
    assert out =~ "left out"

    {rules, rules_status} = plan(dir, "rules")
    assert rules_status != 0
    refute rules =~ "AGDA_PARALLEL_GOALS"
  end

  test "importing a module or listing it puts it in the build" do
    dir = fixture()
    write_module(dir, "agda/Muro/A.agda", ["Muro.B"])
    write_module(dir, "agda/Muro/B.agda", [])
    write_entries(dir, ["agda/Muro/A.agda"])
    assert plan(dir, "check") == {"", 0}

    {_goals, prereqs, recipes} = parse_rules(plan!(dir, "rules"))
    assert "agda-unit-Muro.B" in Map.fetch!(prereqs, "agda-unit-Muro.A")
    assert Map.has_key?(recipes, "agda-unit-Muro.B")

    listed = fixture()
    write_module(listed, "agda/Muro/A.agda", [])
    write_module(listed, "agda/Muro/Extra.agda", [])
    write_entries(listed, ["agda/Muro/A.agda", "agda/Muro/Extra.agda"])
    assert plan(listed, "check") == {"", 0}
    goals = plan!(listed, "entries") |> non_empty()
    assert goals == ["agda/Muro/A.agda", "agda/Muro/Extra.agda"]
  end

  test "an import cycle is refused" do
    dir = fixture()
    write_module(dir, "agda/Muro/A.agda", ["Muro.B"])
    write_module(dir, "agda/Muro/B.agda", ["Muro.A"])
    write_entries(dir, ["agda/Muro/A.agda", "agda/Muro/B.agda"])
    {out, status} = plan(dir, "check")
    assert status != 0
    assert out =~ "cycle"
    assert out =~ "agda/Muro/A.agda"
    assert out =~ "agda/Muro/B.agda"
  end

  test "a file whose module name does not match its path is refused" do
    dir = fixture()
    File.mkdir_p!(Path.join(dir, "agda/Muro"))

    File.write!(Path.join(dir, "agda/Muro/A.agda"), """
    {-# OPTIONS --safe #-}
    module Muro.Wrong where
    """)

    write_entries(dir, ["agda/Muro/A.agda"])
    {out, status} = plan(dir, "check")
    assert status != 0
    assert out =~ "agda/Muro/A.agda"
    assert out =~ "Muro.Wrong"
  end

  test "independent modules overlap and the lane does not" do
    dir = fixture()

    write_module(dir, "agda/Muro/A.agda", [])
    write_module(dir, "agda/Muro/B.agda", [])
    write_module(dir, "agda/Muro/Soundness/Conv.agda", [])
    write_module(dir, "agda/Muro/Soundness/F32.agda", [])
    write_module(dir, "agda/Muro/Soundness/Views.agda", [])

    entries = [
      "agda/Muro/A.agda",
      "agda/Muro/B.agda",
      "agda/Muro/Soundness/Conv.agda",
      "agda/Muro/Soundness/F32.agda",
      "agda/Muro/Soundness/Views.agda"
    ]

    write_parallel_makefile(dir, entries)
    File.write!(Path.join(dir, "units.mk"), plan!(dir, "rules"))

    heavy = non_empty(plan!(dir, "heavy"))
    assert Enum.sort(heavy) == Enum.sort(Enum.drop(entries, 2))

    log = Path.join(dir, "log")
    stub = write_stub(dir)

    {out, 0} =
      System.cmd(
        "make",
        ["-j2", "agda", "AGDA=#{stub}"],
        cd: dir,
        stderr_to_stdout: true,
        env: default_env(%{"AGDA_STUB_LOG" => log, "AGDA_STUB_SLEEP" => "0.6"})
      )

    assert out =~ "--safe agda/Muro/A.agda"
    intervals = intervals(log)
    assert MapSet.new(Map.keys(intervals)) == MapSet.new(entries)

    heavy_paths = Enum.filter(entries, &String.contains?(&1, "Soundness"))

    for left <- heavy_paths, right <- heavy_paths, left < right do
      refute overlap?(intervals[left], intervals[right]),
             "#{left} overlapped #{right}"
    end

    assert Enum.any?(entries, fn left ->
             Enum.any?(entries, fn right ->
               left < right and overlap?(intervals[left], intervals[right])
             end)
           end)
  end

  defp heavy?(path) do
    path == "agda/Muro/Soundness.agda" or String.starts_with?(path, "agda/Muro/Soundness/")
  end

  defp assert_chain([_only], _prereqs), do: :ok

  defp assert_chain([earlier | [later | _] = rest], prereqs) do
    assert target_name(earlier) in Map.fetch!(prereqs, target_name(later))
    assert_chain(rest, prereqs)
  end

  defp incomparable?(left, right, prereqs) do
    left_name = target_name(left)
    right_name = target_name(right)
    not reaches?(left_name, right_name, prereqs) and not reaches?(right_name, left_name, prereqs)
  end

  defp reaches?(from, to, prereqs) do
    walk([from], MapSet.new(), to, prereqs)
  end

  defp walk([], _seen, _to, _prereqs), do: false

  defp walk([to | _], _seen, to, _prereqs), do: true

  defp walk([node | rest], seen, to, prereqs) do
    if MapSet.member?(seen, node) do
      walk(rest, seen, to, prereqs)
    else
      next = Map.get(prereqs, node, [])
      walk(next ++ rest, MapSet.put(seen, node), to, prereqs)
    end
  end

  defp parse_rules(text) do
    lines = String.split(text, "\n")

    goals =
      lines
      |> Enum.drop_while(&(not String.starts_with?(&1, "AGDA_PARALLEL_GOALS :=")))
      |> Enum.drop(1)
      |> Enum.take_while(&String.starts_with?(&1, "\t"))
      |> Enum.map(fn line ->
        line |> String.trim() |> String.trim_trailing("\\") |> String.trim()
      end)

    {prereqs, recipes} =
      lines
      |> Enum.with_index()
      |> Enum.reduce({%{}, %{}}, fn {line, index}, {prereqs, recipes} ->
        case Regex.run(~r/^(agda-unit-\S*):(.*)$/, line) do
          [_, target, raw_deps] ->
            deps =
              raw_deps
              |> String.split()
              |> Enum.reject(&(&1 == ""))

            recipe = Enum.at(lines, index + 1) |> String.trim_leading("\t")
            {Map.put(prereqs, target, deps), Map.put(recipes, target, recipe)}

          _ ->
            {prereqs, recipes}
        end
      end)

    {goals, prereqs, recipes}
  end

  defp target_name(path) do
    module =
      path
      |> String.trim_leading("agda/")
      |> String.trim_trailing(".agda")
      |> String.replace("/", ".")

    "agda-unit-" <> module
  end

  defp target_path("agda-unit-" <> module) do
    "agda/" <> String.replace(module, ".", "/") <> ".agda"
  end

  defp overlap?({start_a, end_a}, {start_b, end_b}) do
    start_a < end_b and start_b < end_a
  end

  defp intervals(log) do
    File.read!(log)
    |> String.split("\n", trim: true)
    |> Enum.reduce(%{}, fn line, acc ->
      case String.split(line, " ", parts: 3) do
        [kind, stamp, args] when kind in ["start", "end"] ->
          path = args |> String.split() |> List.last()
          time = String.to_float(stamp)
          pair = Map.get(acc, path, {nil, nil})

          pair =
            case kind do
              "start" -> put_elem(pair, 0, time)
              "end" -> put_elem(pair, 1, time)
            end

          Map.put(acc, path, pair)

        _ ->
          acc
      end
    end)
  end

  defp write_stub(dir) do
    path = Path.join(dir, "stub.sh")

    File.write!(path, """
    #!/bin/sh
    start=$(date +%s.%N)
    printf 'start %s %s\\n' "$start" "$*" >> "$AGDA_STUB_LOG"
    if [ -n "${AGDA_STUB_SLEEP-}" ]; then
      sleep "$AGDA_STUB_SLEEP"
    fi
    end=$(date +%s.%N)
    printf 'end %s %s\\n' "$end" "$*" >> "$AGDA_STUB_LOG"
    exit 0
    """)

    File.chmod!(path, 0o755)
    path
  end

  defp fixture do
    dir = Path.join(System.tmp_dir!(), "agda-plan-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp write_module(dir, rel, imports) do
    module =
      rel
      |> String.trim_leading("agda/")
      |> String.trim_trailing(".agda")
      |> String.replace("/", ".")

    body =
      [
        "{-# OPTIONS --safe #-}",
        "module #{module} where"
        | Enum.map(imports, &"open import #{&1}")
      ]
      |> Enum.join("\n")

    path = Path.join(dir, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, body <> "\n")
  end

  defp write_entries(dir, entries) do
    File.write!(Path.join(dir, "Makefile"), makefile(entries, false))
  end

  defp write_parallel_makefile(dir, entries) do
    File.write!(Path.join(dir, "Makefile"), makefile(entries, true))
  end

  defp makefile(entries, include_units?) do
    cmds = Enum.map_join(entries, fn path -> "\t$(AGDA) $(AFLAGS) --safe #{path}\n" end)

    tail =
      if include_units? do
        """
        include units.mk
        .PHONY: agda
        agda: $(AGDA_PARALLEL_GOALS)
        """
      else
        ""
      end

    """
    AGDA ?= agda
    AFLAGS := --no-libraries -i agda --without-K
    agda-safe:
    #{cmds}
    """ <> tail
  end

  defp agda_files(root) do
    root
    |> Path.join("agda/**/*.agda")
    |> Path.wildcard()
    |> Enum.map(&Path.relative_to(&1, root))
    |> Enum.sort()
  end

  defp plan!(root, cmd) do
    case plan(root, cmd) do
      {out, 0} -> out
      {out, status} -> flunk("agda_plan.py #{cmd} exited #{status}\n#{out}")
    end
  end

  defp plan(root, cmd) do
    System.cmd("python3", [@script, cmd, "--root", root],
      cd: File.cwd!(),
      stderr_to_stdout: true
    )
  end

  defp make!(root, args) do
    {out, status} = System.cmd("make", args, cd: root, stderr_to_stdout: true)
    assert status == 0, out
    out
  end

  defp non_empty(text) do
    text |> String.split("\n", trim: true)
  end

  # System.cmd replaces the environment when :env is set.
  defp default_env(extra) do
    System.get_env() |> Map.merge(extra) |> Enum.to_list()
  end
end
