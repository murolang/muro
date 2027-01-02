defmodule Muro.CliTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  test "muro --version matches mix muro --version" do
    assert_same(fn -> Mix.Tasks.Muro.run(["--version"]) end, ["--version"])
    assert_same(fn -> Mix.Tasks.Muro.run(["-v"]) end, ["-v"])
  end

  test "muro with no arguments prints the same usage as --help" do
    version = Mix.Tasks.Muro.version()
    {bare, bare_err, bare_code} = cli([])
    {help, help_err, help_code} = cli(["--help"])
    assert bare_code == 0
    assert help_code == 0
    assert bare_err == ""
    assert help_err == ""
    assert bare == help
    assert bare =~ "muro #{version}, an explicit affine dependent type theory\n"
  end

  test "check --max-states refuses a family whose search passes N states" do
    on_exit(fn -> Application.delete_env(:muro, :family_max_states) end)
    path = "examples/keyed-commands.muro"

    {_out, _err, code} = cli(["check", path])
    assert code == 0

    {_out, err, code} = cli(["check", path, "--max-states", "5"])
    assert code == 1
    assert err =~ "more than 5 reachable states"
    assert err =~ "That is not acceptance"

    {_out, err, code} = cli(["check", path, "--max-states", "0"])
    assert code == 1
    assert err =~ "--max-states must be a positive integer"
  end

  test "an unknown command exits 1" do
    {out, err, code} = cli(["nope"])
    assert code == 1
    assert out == ""
    assert err =~ "usage: muro"
  end

  test "check matches mix muro.check" do
    assert_same(fn -> Mix.Tasks.Muro.Check.run([]) end, ["check"])

    path = "examples/half_ok.muro"
    assert_same(fn -> Mix.Tasks.Muro.Check.run([path]) end, ["check", path])

    bad = "examples/bad_dup.muro"
    assert_same(fn -> Mix.Tasks.Muro.Check.run([bad]) end, ["check", bad])

    assert_same(fn -> Mix.Tasks.Muro.Check.run(["--fuel", "0"]) end, ["check", "--fuel", "0"])

    missing =
      Path.join(
        System.tmp_dir!(),
        "muro-check-missing-#{System.unique_integer([:positive])}.muro"
      )

    assert_same(fn -> Mix.Tasks.Muro.Check.run([missing]) end, ["check", missing])

    assert_same(
      fn -> Mix.Tasks.Muro.Check.run(["--fuel", "0", path, bad]) end,
      ["check", "--fuel", "0", path, bad]
    )
  end

  test "several paths print each single-file report in order, and a repeated path twice" do
    dir = check_dir()
    ok = write_book(dir, "ok.muro", "def ok : run Nat := 0\n")
    bad = write_book(dir, "bad.muro", "def bad : run Nat := true\n")
    again = write_book(dir, "again.muro", "def again : run Nat := 1\n")

    {ok_out, ok_err, ok_code} = cli(["check", ok])
    {bad_out, bad_err, bad_code} = cli(["check", bad])
    assert ok_code == 0
    assert ok_err == ""
    assert bad_code == 1
    assert bad_err != ""

    {out, err, code} = cli(["check", ok, bad, ok])
    assert code == 1
    assert err == ""

    assert out ==
             joined_reports([
               {ok, ok_out <> ok_err},
               {bad, bad_out <> bad_err},
               {ok, ok_out <> ok_err}
             ])

    {good, good_err, good_code} = cli(["check", ok, again])
    assert good_code == 0
    assert good_err == ""
    {again_out, again_err, again_code} = cli(["check", again])
    assert again_code == 0
    assert again_err == ""

    assert good ==
             joined_reports([{ok, ok_out <> ok_err}, {again, again_out <> again_err}])

    assert_same(fn -> Mix.Tasks.Muro.Check.run([ok, bad, again]) end, ["check", ok, bad, again])
  end

  test "a slow first file and a failing middle file still print in argument order" do
    dir = check_dir()
    slow = write_book(dir, "slow.muro", "def slow : run Nat := 0\n")
    mid = write_book(dir, "mid.muro", "def mid : run Nat := true\n")
    fast = write_book(dir, "fast.muro", "def fast : run Nat := 1\n")
    ref = make_ref()
    parent = self()

    :ok =
      Muro.CLI.Check.pace(fn path, phase ->
        if String.starts_with?(path, dir) do
          send(parent, {ref, phase, path, System.monotonic_time(:millisecond)})
          if phase == :start and path == slow, do: Process.sleep(750)
        end
      end)

    {out, err, code} = cli(["check", slow, mid, fast])

    assert code == 1
    assert err == ""

    slow_at = header_at(out, slow)
    mid_at = header_at(out, mid)
    fast_at = header_at(out, fast)
    assert slow_at < mid_at
    assert mid_at < fast_at

    middle = String.slice(out, mid_at, fast_at - mid_at)
    assert middle =~ "mid.muro"
    refute middle =~ "All terms check."

    assert String.slice(out, fast_at, String.length(out)) =~
             "All terms check. Design rule: evidence never becomes a run."

    dones = pace_marks(ref, 6)

    assert Map.fetch!(dones, {:done, slow}) > Map.fetch!(dones, {:done, mid})
    assert Map.fetch!(dones, {:done, slow}) > Map.fetch!(dones, {:done, fast})
  end

  test "a missing file is one refusal, and the other files are still printed" do
    dir = check_dir()
    ok = write_book(dir, "ok.muro", "def ok : run Nat := 0\n")
    missing = Path.join(dir, "gone.muro")

    {out, err, code} = cli(["check", ok, missing, ok])
    assert code == 1
    assert err == ""
    assert out =~ "# #{ok}\n"
    assert out =~ "# #{missing}\n"
    assert out =~ "missing file #{missing}"

    parts = String.split(out, "# #{ok}\n", parts: 3)
    assert length(parts) == 3
    assert Enum.at(parts, 1) =~ "All terms check."
    assert Enum.at(parts, 2) =~ "All terms check."
  end

  test "--fuel is the bound for every file" do
    dir = check_dir()
    small = write_book(dir, "small.muro", "def small : run Nat := 0\n")
    half = "examples/half_ok.muro"

    {one_out, one_err, one_code} = cli(["check", "--fuel", "2", half])
    assert one_code == 1
    assert one_err =~ "out of fuel"

    {out, err, code} = cli(["check", "--fuel", "2", small, half, small])
    assert code == 1
    assert err == ""
    assert out =~ "# #{small}\n"
    assert out =~ "# #{half}\n"
    assert out =~ String.trim_trailing(one_out <> one_err, "\n")

    {bare_out, bare_err, bare_code} = cli(["check", "--fuel", "0"])
    {many_out, many_err, many_code} = cli(["check", "--fuel", "0", small, half])
    assert {many_out, many_err, many_code} == {bare_out, bare_err, bare_code}
  end

  test "emit matches mix muro.emit for each backend" do
    half = "examples/half_ok.muro"
    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half]) end, ["emit", half])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "elixir"]) end, [
      "emit",
      half,
      "--backend",
      "elixir"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run(["examples/meet.muro"]) end, [
      "emit",
      "examples/meet.muro"
    ])

    assert {:raise, "", "unknown backend: fsm"} =
             Muro.CLI.Emit.run(["examples/meet.muro", "--backend", "fsm"])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "exunit"]) end, [
      "emit",
      half,
      "--backend",
      "exunit"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "pytest"]) end, [
      "emit",
      half,
      "--backend",
      "pytest"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "rust-test"]) end, [
      "emit",
      half,
      "--backend",
      "rust-test"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "csharp-test"]) end, [
      "emit",
      half,
      "--backend",
      "csharp-test"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "fsharp-test"]) end, [
      "emit",
      half,
      "--backend",
      "fsharp-test"
    ])

    assert_same(fn -> Mix.Tasks.Muro.Emit.run([half, "--backend", "nope"]) end, [
      "emit",
      half,
      "--backend",
      "nope"
    ])

    for backend <- ["rust", "zig", "asm", "c", "js"] do
      dir = copy_book(backend)
      path = Path.join(dir, "half.muro")
      argv = ["emit", path, "--backend", backend]
      fun = fn -> Mix.Tasks.Muro.Emit.run([path, "--backend", backend]) end

      if backend == "c" do
        # The second build would see a finished NIF and print a different make line.
        mix = capture_task(fun)
        Enum.each(Path.wildcard(Path.join(dir, "*.o")), &File.rm!/1)
        File.rm_rf!(Path.join(dir, "priv"))
        cli = capture_cli(argv)
        assert cli.stdout == mix.stdout
        assert cli.code == mix.code
        assert cli.stderr == mix.stderr
      else
        assert_same(fun, argv)
      end
    end

    otp = copy_example("ping.muro")

    assert_same(
      fn -> Mix.Tasks.Muro.Emit.run([otp, "--backend", "otp"]) end,
      ["emit", otp, "--backend", "otp"]
    )

    place = copy_example("place.muro")

    assert_same(
      fn -> Mix.Tasks.Muro.Emit.run([place, "--node", "a"]) end,
      ["emit", place, "--node", "a"]
    )
  end

  test "emit c outside the loaded Mix project writes only the header and the source" do
    dir = System.tmp_dir!() |> Path.join("muro_cli_c_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "half.muro")
    File.cp!("examples/half_ok.muro", path)

    File.cd!(dir, fn ->
      {out, err, code} = cli(["emit", path, "--backend", "c"])
      assert code == 0
      assert err == ""
      assert out =~ "half.h"
      assert out =~ "half.c"
      refute out =~ "elixir_make"
      refute err =~ "elixir_make"
    end)

    refute File.exists?(Path.join(dir, "half_nif.c"))
    refute File.exists?(Path.join(dir, "half.ex"))
    assert File.regular?(Path.join(dir, "half.h"))
    assert File.regular?(Path.join(dir, "half.c"))

    inside = Path.join(File.cwd!(), "cli_c_#{System.unique_integer([:positive])}")
    File.mkdir_p!(inside)
    on_exit(fn -> File.rm_rf!(inside) end)
    inside_book = Path.join(inside, "half.muro")
    File.cp!("examples/half_ok.muro", inside_book)

    capture_io(fn ->
      File.cd!(inside, fn -> Mix.Tasks.Muro.Emit.run([inside_book, "--backend", "c"]) end)
    end)

    assert File.read!(Path.join(dir, "half.c")) == File.read!(Path.join(inside, "half.c"))
    assert File.read!(Path.join(dir, "half.h")) == File.read!(Path.join(inside, "half.h"))
  end

  test "mix muro.emit outside the loaded project does not build a NIF" do
    dir = System.tmp_dir!() |> Path.join("muro_cli_nif_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "half.muro")
    File.cp!("examples/half_ok.muro", path)

    parent = self()

    out =
      capture_io(fn ->
        err =
          capture_io(:stderr, fn ->
            File.cd!(dir, fn -> Mix.Tasks.Muro.Emit.run([path, "--backend", "c"]) end)
          end)

        send(parent, {:err, err})
      end)

    assert_received {:err, err}
    assert err == ""
    refute out =~ "elixir_make"
    assert File.regular?(Path.join(dir, "half.h"))
    assert File.regular?(Path.join(dir, "half.c"))

    for extra <- ["half_nif.h", "half_nif.c", "half.mk", "half.ex", "priv/half.so"] do
      refute File.exists?(Path.join(dir, extra)), "wrote #{extra}"
    end

    root = File.cwd!()
    nif_dir = Path.join(root, "cli_nif_#{System.unique_integer([:positive])}")
    File.mkdir_p!(nif_dir)
    on_exit(fn -> File.rm_rf!(nif_dir) end)
    nif_book = Path.join(nif_dir, "half.muro")
    File.cp!("examples/half_ok.muro", nif_book)

    capture_io(fn ->
      File.cd!(root, fn -> Mix.Tasks.Muro.Emit.run([nif_book, "--backend", "c"]) end)
    end)

    assert File.regular?(Path.join(nif_dir, "half_nif.c"))
    assert File.regular?(Path.join(nif_dir, "half.ex"))
    assert File.regular?(Path.join(nif_dir, "priv/half.so"))
  end

  test "gen and gen --check match mix muro.gen" do
    left = elixir_project()
    right = elixir_project()
    File.cp_r!(left, right)

    assert_same(
      fn -> File.cd!(left, fn -> Mix.Tasks.Muro.Gen.run([]) end) end,
      ["gen"],
      right
    )

    assert File.read!(Path.join(left, "lib/one.ex")) == File.read!(Path.join(right, "lib/one.ex"))

    assert_same(
      fn -> File.cd!(left, fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end) end,
      ["gen", "--check"],
      left
    )
  end

  test "init on a Mix project matches mix muro.init" do
    left = mix_project()
    right = mix_project()

    assert_same(
      fn -> File.cd!(left, fn -> Mix.Tasks.Muro.Init.run([]) end) end,
      ["init"],
      right
    )

    assert File.read!(Path.join(left, "muro.exs")) == File.read!(Path.join(right, "muro.exs"))
    assert File.dir?(Path.join(right, "priv/muro"))
  end

  test "mutate matches mix muro.mutate, including caps, progress, and exit codes" do
    half = "examples/half_ok.muro"

    none =
      compare(
        fn ->
          Mix.Tasks.Muro.Mutate.run(["--only", "half", "--max-mutants-per-def", "0", half])
        end,
        ["mutate", "--only", "half", "--max-mutants-per-def", "0", half]
      )

    assert none.code == 0
    assert none.stderr == ""
    assert none.stdout =~ "half: re-checked 1 of 5 evidence definitions\n"
    refute none.stdout =~ "half#1"

    json =
      compare(
        fn ->
          Mix.Tasks.Muro.Mutate.run([
            "--only",
            "half",
            "--max-mutants-per-def",
            "0",
            "--json",
            half
          ])
        end,
        ["mutate", "--only", "half", "--max-mutants-per-def", "0", "--json", half]
      )

    assert json.code == 0
    assert json.stderr == ""
    version = Mix.Tasks.Muro.version()

    assert String.starts_with?(
             json.stdout,
             ~s({"book":"#{half}","version":"#{version}","summary":{"killed":0,"surviving":0,"equivalent":0,"out_of_fuel":0,"discarded":0},"mutants":[]}\n)
           )

    quiet = write_book("quiet.muro", quiet_src())

    killed =
      compare(
        fn ->
          Mix.Tasks.Muro.Mutate.run([
            "--only",
            "a",
            "--max-survivors",
            "0",
            "--fuel",
            "200",
            quiet
          ])
        end,
        ["mutate", "--only", "a", "--max-survivors", "0", "--fuel", "200", quiet]
      )

    assert killed.code == 0
    assert killed.stderr =~ "a#1 replace_ctor killed\n"
    refute killed.stderr =~ "survivors exceed"
    assert killed.stdout =~ "surviving: 0\n"

    weak = write_book("weak.muro", weak_src())

    over =
      compare(
        fn -> Mix.Tasks.Muro.Mutate.run(["--max-survivors", "0", weak]) end,
        ["mutate", "--max-survivors", "0", weak]
      )

    assert over.code == 1
    assert over.stdout =~ "surviving: 2\n"
    assert String.ends_with?(over.stderr, "2 survivors exceed --max-survivors 0\n")
    assert over.stderr =~ ~r/not#\d+ \S+ (killed|surviving|equivalent|out_of_fuel|discarded)\n/

    bad = write_book("bad.muro", "def z : run Nat := true\n")

    refused =
      compare(
        fn -> Mix.Tasks.Muro.Mutate.run(["--json", bad]) end,
        ["mutate", "--json", bad]
      )

    assert refused.code == 2
    assert refused.stdout == "Muro v#{version}\n"
    assert refused.stderr =~ "refusing to mutate a book that does not check\n"
    refute refused.stdout =~ "{"
    refute refused.stderr =~ "{"

    for args <- [
          [],
          ["--fuel", "0", half],
          ["--max-mutants-per-def", "-1", half],
          ["--max-mutants", "-1", half],
          ["--timeout-ms", "0", half],
          ["--max-survivors", "-1", half],
          ["--only", "half_ok", half]
        ] do
      compare(fn -> Mix.Tasks.Muro.Mutate.run(args) end, ["mutate" | args])
    end

    vacuity = "test/fixtures/mutate/evidence_vacuity.muro"

    for args <- [
          ["--evidence", "--only", "meaningful-step-go", vacuity],
          ["--evidence", "--only", "missing", vacuity]
        ] do
      compare(fn -> Mix.Tasks.Muro.Mutate.run(args) end, ["mutate" | args])
    end

    ev =
      compare(
        fn ->
          Mix.Tasks.Muro.Mutate.run([
            "--evidence",
            "--max-mutants",
            "4",
            "--json",
            vacuity
          ])
        end,
        ["mutate", "--evidence", "--max-mutants", "4", "--json", vacuity]
      )

    assert ev.code == 0
    ev_decoded = JSON.decode!(ev.stdout)
    assert ev_decoded["truncation"]["truncated"] == true
    assert ev_decoded["truncation"]["selected_candidates"] == 4
    assert Enum.map(ev_decoded["defs"], & &1["name"]) == ["reward", "stepModel"]

    cap_run =
      compare(
        fn ->
          Mix.Tasks.Muro.Mutate.run([
            "--only",
            "half",
            "--max-mutants",
            "5",
            "--json",
            half
          ])
        end,
        ["mutate", "--only", "half", "--max-mutants", "5", "--json", half]
      )

    assert cap_run.code == 0
    cap_decoded = JSON.decode!(cap_run.stdout)
    assert cap_decoded["summary"]["timeout"] == 0
    assert cap_decoded["truncation"]["truncated"] == true
    assert cap_decoded["truncation"]["total_candidates"] == 17
    assert cap_decoded["truncation"]["selected_candidates"] == 5
    assert Enum.map(cap_decoded["defs"], & &1["name"]) == ["half"]
  end

  test "the release workflow builds the five assets and smokes Linux and Windows" do
    text = File.read!(".github/workflows/release.yml")
    smoke = File.read!("scripts/release-linux-smoke.sh")
    win_smoke = File.read!("scripts/release-windows-smoke.ps1")
    assert text =~ "tags:"
    assert text =~ "- \"v*\""
    assert text =~ "pull_request:"
    assert text =~ "workflow_dispatch:"
    assert text =~ "macos-aarch64"
    assert text =~ "macos-x86_64"
    assert text =~ "linux-x86_64"
    assert text =~ "linux-aarch64"
    assert text =~ "windows-x86_64.exe"
    assert text =~ "7zip"
    assert text =~ "p7zip-full"
    refute text =~ "musl"
    assert text =~ "zig-${zarch}-linux-0.15.2"
    assert text =~ "0.15.2"
    assert text =~ "scripts/release-linux-smoke.sh"
    assert text =~ "scripts/release-windows-smoke.ps1"
    assert text =~ "vars.CI_RUNNER"
    assert text =~ "runs-on: windows-latest"

    assert length(Regex.scan(~r/runs-on: \$\{\{ vars\.CI_RUNNER \}\}/, text)) == 2
    assert length(Regex.scan(~r/runs-on: windows-latest/, text)) == 1

    refute text =~ "vars.CI_RUNNER ||"
    assert text =~ "inputs.tag || github.sha"
    assert text =~ "inputs.tag || github.ref_name"
    refute text =~ "github.event_name == 'workflow_call'"

    assert smoke =~ "muro --version"
    assert smoke =~ "muro check"
    assert smoke =~ "muro emit /tmp/one.muro --backend rust"
    assert smoke =~ "ubuntu:24.04"
    assert win_smoke =~ "--version"
    assert win_smoke =~ "examples/half_ok.muro"
    assert win_smoke =~ "std:bool.muro"
    assert win_smoke =~ "--backend"
    refute text =~ "hex.publish"
  end

  test "the release is created only after Linux and Windows smokes succeed" do
    text = File.read!(".github/workflows/release.yml")
    refute text =~ "actions/upload-artifact"
    refute text =~ "actions/download-artifact"
    [before_win_smoke, after_win_smoke] = String.split(text, "\n  smoke-windows:\n", parts: 2)
    [win_smoke_job, publish_job] = String.split(after_win_smoke, "\n  publish:\n", parts: 2)
    refute before_win_smoke =~ "gh release"
    refute win_smoke_job =~ "gh release"
    assert publish_job =~ "needs: [release, smoke-windows]"
    assert publish_job =~ "gh release create"
    assert publish_job =~ "gh release upload"
    assert publish_job =~ "--clobber"
    assert publish_job =~ "inputs.dry_run"
    assert publish_job =~ "github.event_name != 'pull_request'"
  end

  test "CI publishes to Hex after Elixir on main and calls the release workflow" do
    release = File.read!(".github/workflows/release.yml")
    ci = File.read!(".github/workflows/ci.yml")
    refute File.exists?(".github/workflows/publish.yml")
    [_, text] = String.split(ci, "\n  publish:\n", parts: 2)

    assert text =~ "vars.CI_RUNNER"
    refute text =~ "vars.CI_RUNNER ||"
    refute release =~ "vars.CI_RUNNER ||"
    refute ci =~ "vars.CI_RUNNER ||"
    assert length(Regex.scan(~r/runs-on: \$\{\{ vars\.CI_RUNNER \}\}/, text)) == 1
    assert length(Regex.scan(~r/runs-on: \$\{\{ vars\.CI_RUNNER \}\}/, release)) == 2
    assert length(Regex.scan(~r/runs-on: \$\{\{ vars\.CI_RUNNER \}\}/, ci)) == 8

    [_, after_slow] = String.split(ci, "\n  elixir-slow:\n", parts: 2)
    [slow_job, after_agda] = String.split(after_slow, "\n  agda:\n", parts: 2)
    [agda_job, after_agree] = String.split(after_agda, "\n  agda-agree:\n", parts: 2)
    [agda_agree_job, _] = String.split(after_agree, "\n  visor:\n", parts: 2)
    [publish_job, binaries_job] = String.split(text, "\n  binaries:\n", parts: 2)

    assert slow_job =~ ~r/^\s*needs: changes$/m
    assert slow_job =~ "if: ${{ !cancelled() && needs.changes.outputs.elixir != 'false' }}"
    assert slow_job =~ "runs-on: ${{ vars.CI_RUNNER }}"

    assert slow_job =~
             "mix test --warnings-as-errors --only slow --max-cases 3 test/muro_synth_loop_test.exs test/muro_ir_diff_test.exs"

    # Agda is gated by the changes job, never by a workflow paths: filter,
    # so the required Agda check reports (as skipped) on every pull request.
    # It also waits for publish so Hex and tag runs first on main, while
    # keeping !cancelled() so a skipped or failed publish (or failed
    # changes or Elixir) does not skip Agda.
    refute ci =~ ~r/^\s*paths(-ignore)?:/m
    assert agda_job =~ ~r/^\s*needs: \[changes, elixir, publish\]$/m
    assert agda_job =~ "if: ${{ !cancelled() && needs.changes.outputs.agda != 'false' }}"
    refute agda_job =~ "needs.publish.result"
    assert ci =~ "git diff --no-renames --name-only HEAD^1 HEAD"
    assert ci =~ ~S"^(agda/|Makefile$|scripts/agda_plan\.py$|\.github/workflows/ci\.yml$)"

    # Agda agreement waits for Agda (and transitively publish) and still
    # runs when Agda is skipped on pull requests that do not touch Agda.
    assert agda_agree_job =~ ~r/^\s*needs: \[changes, elixir, agda\]$/m
    assert agda_agree_job =~ "!cancelled()"

    assert agda_agree_job =~
             "(needs.elixir.result == 'success' || needs.elixir.result == 'skipped')"

    assert agda_agree_job =~ "(needs.agda.result == 'success' || needs.agda.result == 'skipped')"
    refute agda_agree_job =~ "needs.publish.result"

    # Elixir and muro_visor are skipped, and Docs runs, only when the
    # changes job found nothing but documentation.
    assert ci =~ "needs.changes.outputs.elixir != 'false'"
    assert ci =~ "needs.changes.outputs.elixir == 'false'"

    assert ci =~
             ~S"docs='(^|/)[^/]*\.md$|^llms\.txt$|^(ui/)?LICENSE[^/]*$|^manual/manifest\.yml$'"

    # The publish job is queued only after Elixir and Elixir slow succeed, so
    # it never holds a runner while waiting, and it runs only for a push to
    # main. Neither publish nor binaries depends on Agda, avoiding any cycle.
    assert publish_job =~ ~r/^\s*needs: \[elixir, elixir-slow\]$/m
    assert publish_job =~ "if: github.event_name == 'push' && github.ref == 'refs/heads/main'"
    assert binaries_job =~ ~r/^\s*needs: publish$/m
    assert binaries_job =~ "if: needs.publish.outputs.release == 'true'"
    assert text =~ "group: publish-hex-main"
    refute text =~ "check-runs"
    refute ci =~ "check_name=Elixir"
    # A later push to main never cancels an earlier publish.
    assert ci =~ "github.event_name == 'pull_request' && github.ref || github.sha"
    assert text =~ "already on Hex"
    assert text =~ "needed=false"
    assert text =~ "git push origin"
    assert text =~ "refs/tags/"
    assert text =~ "uses: ./.github/workflows/release.yml"
    assert release =~ "workflow_call:"
    assert text =~ "needs.publish.outputs.release == 'true'"
    assert text =~ "steps.plan.outputs.release"
    assert release =~ "inputs.tag || github.sha"
    refute release =~ "hex.publish"
    refute text =~ "cd ui"
    refute text =~ "packages/muro_visor"
    assert text =~ "mix hex.publish package --yes"
    assert text =~ "mix deps.get"
    assert text =~ "release-binaries-"

    # Every plan outcome: a merge without a version bump is a quiet no-op,
    # and a needed publish with the tag on another commit stops.
    assert text =~ "create_tag=true"
    assert text =~ "release=false"
    assert text =~ "leaving the tag and skipping the binary build"
    assert text =~ "was not published."
    assert text =~ "if: steps.plan.outputs.create_tag == 'true'"
    assert text =~ "if: steps.hex.outputs.needed == 'true'"

    # The version is checked before any shell uses it, and values reach
    # run: blocks through env, never through ${{ }} interpolation.
    assert text =~ "invalid mix.exs version"
    assert release =~ "invalid mix.exs version"

    for wf <- [ci, release] do
      for block <-
            Regex.scan(~r/run: \|\n((?:          .*\n|\s*\n)+)/, wf, capture: :all_but_first) do
        refute hd(block) =~ "${{"
      end
    end

    refute text =~ "actions: read"
  end

  test "Elixir slow CI job runs only and all test files carrying a :slow tag" do
    ci = File.read!(".github/workflows/ci.yml")
    [_, after_slow] = String.split(ci, "\n  elixir-slow:\n", parts: 2)
    [slow_job, _] = String.split(after_slow, "\n  agda:\n", parts: 2)

    [_, cmd_tail] =
      Regex.run(
        ~r/mix test --warnings-as-errors --only slow --max-cases 3([^\n]*(?:\n[ \t]+test\/[^\n]*)*)/,
        slow_job
      )

    listed = String.split(cmd_tail, ~r/\s+/, trim: true)

    assert listed != [], "elixir-slow must pass explicit test files to mix test"
    assert listed == Enum.uniq(listed), "duplicate test file in elixir-slow: #{inspect(listed)}"

    for path <- listed do
      assert File.regular?(path), "elixir-slow lists missing test file #{path}"
    end

    discovered =
      Path.wildcard("test/**/*_test.exs")
      |> Enum.filter(&source_has_slow_tag?(File.read!(&1)))
      |> Enum.sort()

    assert discovered != []

    assert Enum.sort(listed) == discovered,
           "elixir-slow in .github/workflows/ci.yml must list every test file with a :slow tag; " <>
             "listed=#{inspect(Enum.sort(listed))}, discovered=#{inspect(discovered)}"

    # Verify the AST detector catches every ExUnit :slow tag form and ignores non-tags.
    assert source_has_slow_tag?("defmodule A do\n  @tag :slow\nend\n")
    assert source_has_slow_tag?("defmodule A do\n  @moduletag :slow\nend\n")
    assert source_has_slow_tag?("defmodule A do\n  @describetag :slow\nend\n")
    assert source_has_slow_tag?("defmodule A do\n  @tag slow: true\nend\n")
    assert source_has_slow_tag?("defmodule A do\n  @tag [:other, :slow]\nend\n")
    assert source_has_slow_tag?("defmodule A do\n  @tag timeout: 1_000, slow: true\nend\n")
    refute source_has_slow_tag?("defmodule A do\n  @tag slow: false\nend\n")
    refute source_has_slow_tag?("defmodule A do\n  # @tag :slow\nend\n")
    refute source_has_slow_tag?("defmodule A do\n  def f, do: GenServer.call(p, :slow)\nend\n")
  end

  defp source_has_slow_tag?(src) do
    if String.contains?(src, "slow") do
      {_, found} =
        src
        |> Code.string_to_quoted!()
        |> Macro.prewalk(false, fn
          {:@, _, [{attr, _, [arg]}]} = node, acc
          when attr in [:tag, :moduletag, :describetag] ->
            {node, acc or slow_tag_arg?(arg)}

          node, acc ->
            {node, acc}
        end)

      found
    else
      false
    end
  end

  defp slow_tag_arg?(:slow), do: true

  defp slow_tag_arg?(list) when is_list(list) do
    Enum.any?(list, fn
      :slow -> true
      {:slow, val} -> val != false
      _ -> false
    end)
  end

  defp slow_tag_arg?(_), do: false

  test "Agda agreement skips only paths that cannot change the comparison" do
    ci = File.read!(".github/workflows/ci.yml")
    assert ci =~ "agree: ${{ steps.diff.outputs.agree }}"
    assert ci =~ "needs.changes.outputs.agree != 'false'"
    assert ci =~ "needs.changes.outputs.elixir != 'false'"
    assert ci =~ "bash scripts/ci_agree_paths.sh HEAD^1"
    assert ci =~ "lib/muro/emit/nat_prim.ex"
    assert ci =~ "ui/mix.exs"
    assert ci =~ "ui/test/package_test.exs"
    assert ci =~ "agree_decision=true"
    assert ci =~ "echo \"agree=true\" >> \"$GITHUB_OUTPUT\""
    assert ci =~ "echo \"agree=false\" >> \"$GITHUB_OUTPUT\""
    assert ci =~ ~S"^(agda/|Makefile$|scripts/agda_plan\.py$|\.github/workflows/ci\.yml$)"
    assert File.read!("Makefile") =~ "mix muro.agree --checker $(AGREE_BIN) --jobs 3"

    for {paths, want} <- agreement_samples() do
      assert agree_decision(paths) == want, inspect(paths)
    end
  end

  test "version-only stamps with allowlisted emitters skip agreement" do
    repo = agree_repo!()
    write_agree_tree(repo, "0.28.38", "base")
    base = agree_commit!(repo, "base")

    write_agree_tree(repo, "0.28.39", "stamp")
    stamp = agree_commit!(repo, "stamp")
    assert agree_from_git(repo, base) == "false"
    assert agree_from_git(repo, base, head: stamp) == "false"

    # The checker reads NatPrim, so that path still runs agreement.
    nat = Path.join(repo, "lib/muro/emit/nat_prim.ex")
    File.mkdir_p!(Path.dirname(nat))
    File.write!(nat, "defmodule Muro.Emit.NatPrim do\nend\n")
    nested = Path.join(repo, "lib/muro/emit/nat_prim/op.ex")
    File.mkdir_p!(Path.dirname(nested))
    File.write!(nested, "defmodule Muro.Emit.NatPrim.Op do\nend\n")
    agree_commit!(repo, "nat")
    assert agree_from_git(repo, stamp) == "true"

    # @version and version: on their own lines, plus an emitter edit.
    agree_reset!(repo, base)
    File.write!(Path.join(repo, "mix.exs"), ~s(@version "0.28.38"\nversion: "0.28.38",\n))
    attr_base = agree_commit!(repo, "attr base")
    File.write!(Path.join(repo, "mix.exs"), ~s(@version "0.28.39"\nversion: "0.28.39",\n))

    File.write!(
      Path.join(repo, "lib/muro/emit/cobol.ex"),
      "defmodule Muro.Emit.Cobol do\n  # attr\nend\n"
    )

    agree_commit!(repo, "attr stamp")
    assert agree_from_git(repo, attr_base) == "false"
  end

  test "a non-version edit of a version file runs agreement" do
    repo = agree_repo!()
    write_agree_tree(repo, "0.28.38", "base")
    base = agree_commit!(repo, "base")

    mix = Path.join(repo, "mix.exs")
    File.write!(mix, String.replace(File.read!(mix), ~s/{:nx, "~> 0.9"/, ~s/{:nx, "~> 0.10"/))
    agree_commit!(repo, "deps")
    assert agree_from_git(repo, base) == "true"

    agree_reset!(repo, base)
    ui = Path.join(repo, "ui/mix.exs")
    File.write!(ui, String.replace(File.read!(ui), "override: true", "override: false"))
    agree_commit!(repo, "override")
    assert agree_from_git(repo, base) == "true"

    agree_reset!(repo, base)
    pkg = Path.join(repo, "ui/test/package_test.exs")

    File.write!(
      pkg,
      String.replace(File.read!(pkg), "opts[:override] == true", "opts[:override] == false")
    )

    agree_commit!(repo, "assert")
    assert agree_from_git(repo, base) == "true"

    # A version pin that arrives by add, delete, or rename is not a modification.
    agree_reset!(repo, base)
    System.cmd("git", ["rm", "-q", "mix.exs"], cd: repo, env: agree_git_env())
    agree_commit!(repo, "delete mix.exs")
    assert agree_from_git(repo, base) == "true"

    agree_reset!(repo, base)
    System.cmd("git", ["mv", "mix.exs", "mix-renamed.exs"], cd: repo, env: agree_git_env())
    agree_commit!(repo, "rename mix.exs")
    assert agree_from_git(repo, base) == "true"

    agree_reset!(repo, base)
    System.cmd("git", ["rm", "-q", "mix.exs"], cd: repo, env: agree_git_env())
    dropped = agree_commit!(repo, "drop mix.exs")
    File.write!(mix, ~s(      version: "0.28.39",\n))
    agree_commit!(repo, "add mix.exs")
    assert agree_from_git(repo, dropped) == "true"
  end

  test "a missing base ref or a failed diff runs agreement" do
    repo = agree_repo!()
    write_agree_tree(repo, "0.28.38", "base")
    base = agree_commit!(repo, "base")
    write_agree_tree(repo, "0.28.39", "stamp")
    agree_commit!(repo, "stamp")

    paths = ["mix.exs", "lib/muro/emit/cobol.ex"]
    assert agree_decision(paths, cd: repo, base: "refs/does-not-exist") == "true"
    assert agree_decision(paths, cd: repo, base: base, head: "refs/no-such-head") == "true"

    stub = Path.join(repo, "bin")
    File.mkdir_p!(stub)
    real_git = System.find_executable("git")

    File.write!(Path.join(stub, "git"), """
    #!/bin/sh
    if [ "$1" = "rev-parse" ]; then
      exec "#{real_git}" "$@"
    fi
    echo "fatal: simulated diff failure" >&2
    exit 128
    """)

    File.chmod!(Path.join(stub, "git"), 0o755)
    env = [{"PATH", stub <> ":" <> System.get_env("PATH")}]
    assert agree_decision(paths, cd: repo, base: base, env: env) == "true"
  end

  defp agreement_samples do
    skip = [
      ["lib/muro/emit/cobol.ex"],
      [
        "lib/muro/emit/cobol/pack.ex",
        "test/muro_emit_cobol_test.exs",
        "CHANGELOG.md",
        "manual/cobol.md",
        "README.md",
        "llms.txt",
        "LICENSE",
        "ui/LICENSE",
        "manual/manifest.yml",
        ".github/workflows/release.yml",
        "docs/js-backend.md",
        "AGENTS.md"
      ],
      ["test/support/foo.ex", "test/fixtures/check-json/slow.json"],
      [".github/workflows/release.yml"]
    ]

    run = [
      [],
      ["lib/muro/check.ex"],
      ["lib/muro/emit.ex"],
      ["lib/mix/tasks/muro.agree.ex"],
      ["test/fixtures/foo.muro"],
      ["test/a/b.muro"],
      ["examples/half_ok.muro"],
      ["lib/muro/std/bool.muro"],
      ["lib/muro/prelude.muro"],
      ["agda/Muro/Check.agda"],
      ["mix.exs"],
      ["ui/mix.exs"],
      ["ui/test/package_test.exs"],
      [
        "mix.exs",
        "ui/mix.exs",
        "ui/test/package_test.exs",
        "lib/muro/emit/cobol.ex"
      ],
      ["lib/muro/emit/nat_prim.ex"],
      ["lib/muro/emit/nat_prim/op.ex"],
      ["lib/muro/emit/cobol/pack.ex", "lib/muro/emit/nat_prim.ex"],
      ["mix.lock"],
      ["Makefile"],
      ["scripts/agda_plan.py"],
      ["scripts/ci_agree_paths.sh"],
      ["mise.toml"],
      [".github/workflows/ci.yml"],
      ["lib/muro/emit/cobol.ex", "lib/muro/check.ex"],
      ["ui/lib/muro_visor.ex"],
      ["core-erlang/book.muro"]
    ]

    Enum.map(skip, &{&1, "false"}) ++ Enum.map(run, &{&1, "true"})
  end

  defp agree_decision(paths, opts \\ []) do
    input =
      case paths do
        [] -> ""
        _ -> Enum.join(paths, "\n") <> "\n"
      end

    file =
      Path.join(System.tmp_dir!(), "muro-agree-paths-#{System.unique_integer([:positive])}")

    File.write!(file, input)
    script = Path.expand("scripts/ci_agree_paths.sh")
    base = Keyword.get(opts, :base, "")
    head = Keyword.get(opts, :head, "")
    cd = Keyword.get(opts, :cd, File.cwd!())
    cmd_opts = [cd: cd]
    cmd_opts = if opts[:env], do: Keyword.put(cmd_opts, :env, opts[:env]), else: cmd_opts

    try do
      {out, 0} =
        System.cmd(
          "bash",
          ["-c", "bash \"$1\" \"$2\" \"$3\" < \"$4\"", "bash", script, base, head, file],
          cmd_opts
        )

      String.trim(out)
    after
      File.rm(file)
    end
  end

  defp agree_repo! do
    repo =
      Path.join(System.tmp_dir!(), "muro-agree-repo-#{System.unique_integer([:positive])}")

    File.mkdir_p!(repo)
    on_exit(fn -> File.rm_rf!(repo) end)
    agree_git!(repo, ["init", "-q"])
    repo
  end

  defp agree_git_env do
    [
      {"GIT_CONFIG_GLOBAL", "/dev/null"},
      {"GIT_CONFIG_SYSTEM", "/dev/null"},
      {"GIT_CONFIG_NOSYSTEM", "1"},
      {"GIT_AUTHOR_NAME", "Test"},
      {"GIT_AUTHOR_EMAIL", "test@example.com"},
      {"GIT_COMMITTER_NAME", "Test"},
      {"GIT_COMMITTER_EMAIL", "test@example.com"}
    ]
  end

  defp agree_git!(repo, args) do
    {out, status} =
      System.cmd(
        "git",
        [
          "-c",
          "commit.gpgsign=false",
          "-c",
          "user.name=Test",
          "-c",
          "user.email=test@example.com"
        ] ++
          args,
        cd: repo,
        env: agree_git_env(),
        stderr_to_stdout: true
      )

    assert status == 0, out
    out
  end

  defp agree_commit!(repo, message) do
    agree_git!(repo, ["add", "-A"])
    agree_git!(repo, ["commit", "-q", "-m", message])
    String.trim(agree_git!(repo, ["rev-parse", "HEAD"]))
  end

  defp agree_reset!(repo, rev) do
    agree_git!(repo, ["reset", "--hard", "-q", rev])
  end

  defp agree_from_git(repo, base, opts \\ []) do
    head = Keyword.get(opts, :head, "HEAD")

    {files, 0} =
      System.cmd(
        "git",
        ["diff", "--no-renames", "--name-only", base, head],
        cd: repo,
        env: agree_git_env()
      )

    decision_opts = [cd: repo, base: base]

    decision_opts =
      if head == "HEAD", do: decision_opts, else: Keyword.put(decision_opts, :head, head)

    agree_decision(String.split(files, "\n", trim: true), decision_opts)
  end

  defp write_agree_tree(repo, version, mark) do
    files = %{
      "mix.exs" => agree_mix(version),
      "ui/mix.exs" => agree_ui_mix(version),
      "ui/test/package_test.exs" => agree_pkg(version),
      "lib/muro/emit/cobol.ex" => "defmodule Muro.Emit.Cobol do\n  # #{mark}\nend\n",
      "lib/muro/emit/cobol/pack.ex" => "defmodule Muro.Emit.Cobol.Pack do\n  # #{mark}\nend\n"
    }

    for {rel, body} <- files do
      path = Path.join(repo, rel)
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, body)
    end
  end

  defp agree_mix(version) do
    """
    defmodule Muro.MixProject do
      use Mix.Project

      def project do
        [
          app: :muro,
          version: "#{version}",
          elixir: "~> 1.15",
          deps: deps()
        ]
      end

      defp deps do
        [
          {:nx, "~> 0.9", optional: true}
        ]
      end
    end
    """
  end

  defp agree_ui_mix(version) do
    """
    defmodule MuroVisor.MixProject do
      def muro_dependency(argv, checkout_exists, muro_path) do
        cond do
          publishing?(argv) ->
            {:muro, "~> #{version}"}

          is_binary(muro_path) and muro_path != "" ->
            {:muro, "~> #{version}", path: muro_path, override: true}

          checkout_exists ->
            {:muro, "~> #{version}", path: Path.expand("..", __DIR__), override: true}

          true ->
            {:muro, "~> #{version}"}
        end
      end
    end
    """
  end

  defp agree_pkg(version) do
    """
    defmodule MuroVisor.PackageTest do
      use ExUnit.Case, async: false

      test "publishing depends on muro by version" do
        assert MuroVisor.MixProject.muro_dependency(["hex.publish"], true, nil) ==
                 {:muro, "~> #{version}"}

        assert MuroVisor.MixProject.muro_dependency(["hex.build"], true, "/tmp/muro-src") ==
                 {:muro, "~> #{version}"}

        assert MuroVisor.MixProject.muro_dependency(["deps.get"], false, nil) ==
                 {:muro, "~> #{version}"}

        {:muro, "~> #{version}", opts} =
          MuroVisor.MixProject.muro_dependency(["test"], true, nil)

        {:muro, "~> #{version}", opts} =
          MuroVisor.MixProject.muro_dependency(["deps.get"], false, "/tmp/muro-src")

        assert opts[:override] == true
      end
    end
    """
  end

  defp assert_same(fun, argv, cd \\ nil) do
    compare(fun, argv, cd)
  end

  defp compare(fun, argv, cd \\ nil) do
    mix = capture_task(fun)
    cli = if cd, do: File.cd!(cd, fn -> capture_cli(argv) end), else: capture_cli(argv)

    assert cli.stdout == mix.stdout
    assert cli.code == mix.code

    if mix.message do
      assert mix.stderr == ""
      assert cli.stderr == Muro.CLI.ensure_nl(mix.message)
    else
      assert cli.stderr == mix.stderr
    end

    cli
  end

  defp capture_task(fun) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            result =
              try do
                fun.()
                {:ok, 0, nil}
              rescue
                error in Mix.Error -> {:raise, 1, error.message}
              catch
                :exit, {:shutdown, code} -> {:exit, code, nil}
              end

            send(parent, {:result, result})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:result, {_kind, code, message}}
    %{stdout: strip(stdout), stderr: stderr, code: code, message: message}
  end

  defp capture_cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    %{stdout: stdout, stderr: stderr, code: code}
  end

  defp cli(argv) do
    got = capture_cli(argv)
    {got.stdout, got.stderr, got.code}
  end

  defp check_dir do
    dir = Path.join(System.tmp_dir!(), "muro_check_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    on_exit(fn ->
      Muro.CLI.Check.pace(nil)
      File.rm_rf!(dir)
    end)

    dir
  end

  defp write_book(dir, name, body) do
    path = Path.join(dir, name)
    File.write!(path, body)
    path
  end

  defp joined_reports(pairs) do
    Enum.map_join(pairs, "\n", fn {path, body} ->
      "# " <> path <> "\n" <> Muro.CLI.ensure_nl(String.trim_trailing(body, "\n"))
    end)
  end

  defp header_at(text, path) do
    needle = "# " <> path <> "\n"

    case :binary.match(text, needle) do
      {at, _len} -> at
      :nomatch -> flunk("missing header for #{path}\n#{text}")
    end
  end

  defp pace_marks(ref, n) do
    Enum.reduce(1..n, %{}, fn _, acc ->
      assert_received {^ref, phase, path, at}
      Map.put(acc, {phase, path}, at)
    end)
  end

  defp strip(text), do: Muro.Test.MixOutput.drop_project_headers(text)

  defp copy_book(backend) do
    dir =
      if backend == "c" do
        path = Path.join(File.cwd!(), "cli_emit_#{System.unique_integer([:positive])}")
        File.mkdir_p!(path)
        path
      else
        path = Path.join(System.tmp_dir!(), "muro_cli_#{System.unique_integer([:positive])}")
        File.mkdir_p!(path)
        path
      end

    on_exit(fn -> File.rm_rf!(dir) end)
    File.cp!("examples/half_ok.muro", Path.join(dir, "half.muro"))
    dir
  end

  defp copy_example(name) do
    dir = Path.join(System.tmp_dir!(), "muro_cli_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.cp!(Path.join("examples", name), path)
    path
  end

  defp elixir_project do
    dir = Path.join(System.tmp_dir!(), "muro_cli_gen_#{System.unique_integer([:positive])}")
    File.mkdir_p!(Path.join(dir, "priv/muro"))
    on_exit(fn -> File.rm_rf!(dir) end)
    File.write!(Path.join(dir, "priv/muro/one.muro"), "def one : run Nat := suc 0\n")
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
        {"priv/muro/one.muro", MyApp.One, "lib/one.ex"}
      ]
    ]
    """)

    dir
  end

  defp write_book(name, src) do
    dir = Path.join(System.tmp_dir!(), "muro_cli_mut_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp quiet_src do
    """
    def a : run Nat := 0
    def b : run Nat := 0
    def a_ok : evidence {a ≡ 0 : Nat} := refl
    def b_ok : evidence {b ≡ 0 : Nat} := refl
    """
  end

  defp weak_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool

    def not : run Π (b : Bool) → Bool :=
      λ (b : Bool) →
        match b motive (λ _ → Bool)
          | true => false
          | false => true

    def not_true : evidence {not true ≡ false : Bool} := refl
    """
  end

  defp mix_project do
    dir = Path.join(System.tmp_dir!(), "muro_cli_init_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    File.write!(Path.join(dir, "mix.exs"), """
    defmodule Tmp.MixProject do
      use Mix.Project
      def project, do: [app: :tmp, version: "0.0.1"]
    end
    """)

    dir
  end
end
