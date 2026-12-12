defmodule Muro.EmitVContracts.Probe do
  @moduledoc false

  def classify do
    v = System.get_env("MURO_V_VERIFY") || System.find_executable("v")
    z3 = System.get_env("Z3_EXE") || System.find_executable("z3")
    require? = System.get_env("MURO_REQUIRE_V_VERIFY") == "1"

    case ready(v, z3) do
      :ok -> {:run, v, z3}
      {:missing, reason} when require? -> {:fail, reason}
      {:missing, reason} -> {:skip, reason}
    end
  end

  defp ready(nil, _), do: {:missing, "v with verify was not found"}
  defp ready(_, nil), do: {:missing, "z3 was not found"}

  defp ready(v, z3) do
    case System.cmd(v, ["verify", "--help"], stderr_to_stdout: true, env: [{"Z3_EXE", z3}]) do
      {out, 0} ->
        if String.contains?(out, "allow-skips") do
          :ok
        else
          {:missing, "v verify is not available"}
        end

      _ ->
        {:missing, "v verify is not available"}
    end
  end
end

defmodule Muro.EmitVContractsLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @class Muro.EmitVContracts.Probe.classify()
  @mode elem(@class, 0)
  @v if(@mode == :run, do: elem(@class, 1), else: nil)
  @z3 if(@mode == :run, do: elem(@class, 2), else: nil)

  if @mode == :skip do
    @moduletag skip: elem(@class, 1)
  end

  if @mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_V_VERIFY=1 but #{elem(@class, 1)}")
    end
  end

  @tag :live
  test "v verify accepts the contracted example and word_kind" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    out = verify!(dir, "v_contracts.v")
    assert out =~ "0 disproved"
    assert out =~ "proved postcondition of `inc`"
    assert out =~ "proved postcondition of `bump`"
    assert out =~ "proved postcondition of `sl`"

    plain = emit!("examples/word_kind.muro", [])
    flagged = emit!("examples/word_kind.muro", contracts: true)

    assert File.read!(Path.join(plain, "word_kind.v")) ==
             File.read!(Path.join(flagged, "word_kind.v"))

    word = verify!(flagged, "word_kind.v")
    assert word =~ "0 disproved"
  end

  test "a call inside the hypothesis runs, and a call outside it stops" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    file = Path.join(dir, "v_contracts.v")
    main = main_of(File.read!(file))

    File.write!(
      file,
      main <>
        """
        fn main() {
        \tprintln(inc(u32(1)))
        \tprintln(bump(u8(3)))
        \tmut s := []u8{}
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \ts << u8(9)
        \tprintln(sl(s))
        }
        """
    )

    {out, code} = vrun!(dir, file)
    assert code == 0, out
    assert out =~ "2\n4\n5\n"

    File.write!(
      file,
      main <>
        """
        fn main() {
        \tprintln(inc(u32(4294967295)))
        }
        """
    )

    {bad, code} = vrun!(dir, file)
    assert code != 0, bad
  end

  test "a tampered ensures is disproved" do
    dir = emit!("examples/v_contracts.muro", contracts: true)
    file = Path.join(dir, "v_contracts.v")
    body = File.read!(file)
    assert String.contains?(body, "ensures result == n + 1")

    tampered =
      String.replace(body, "ensures result == n + 1", "ensures result == n + 2", global: false)

    File.write!(file, tampered)
    {out, code} = verify(dir, "v_contracts.v")
    assert code == 1, out
    assert out =~ "disproved"
  end

  defp emit!(rel, opts) do
    dir = fresh!()
    name = Path.basename(rel)
    path = Path.join(dir, name)
    File.cp!(rel, path)
    assert {:ok, [file]} = Muro.emit_v(path, opts)
    assert File.regular?(file)
    dir
  end

  defp main_of(src) do
    String.replace(src, "module v_contracts\n", "module main\n", global: false)
  end

  defp verify!(dir, name) do
    {out, code} = verify(dir, name)
    assert code == 0, out
    out
  end

  defp verify(dir, name) do
    System.cmd(@v, ["verify", "--allow-skips", name],
      cd: dir,
      stderr_to_stdout: true,
      env: [{"Z3_EXE", @z3}]
    )
  end

  defp vrun!(dir, file) do
    System.cmd(@v, ["-cc", "gcc", "run", file],
      cd: dir,
      stderr_to_stdout: true,
      env: [{"Z3_EXE", @z3}]
    )
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-vc-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end

defmodule Muro.EmitVContracts052Test do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @v System.get_env("MURO_V_052")

  if @v in [nil, ""] do
    @moduletag skip: "MURO_V_052 is not set"
  end

  test "default V output runs on V 0.5.2" do
    dir = Path.join(System.tmp_dir!(), "muro-vc-052-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "v_contracts.muro")
    File.cp!("examples/v_contracts.muro", path)
    assert {:ok, [file]} = Muro.emit_v(path)
    body = File.read!(file)
    refute body =~ "requires"
    refute body =~ "ensures"

    main =
      body
      |> String.replace("module v_contracts\n", "module main\n", global: false)
      |> Kernel.<>("""
      fn main() {
      \tprintln(inc(u32(1)))
      \tprintln(id(u32(4)))
      }
      """)

    File.write!(file, main)

    {out, code} =
      System.cmd(@v, ["-cc", "gcc", "-prod", "run", file], cd: dir, stderr_to_stdout: true)

    assert code == 0, out
    assert out =~ "2"
    assert out =~ "4"

    assert {:ok, [cfile]} = Muro.emit_v(path, contracts: true)

    rejected_src =
      File.read!(cfile)
      |> String.replace("module v_contracts\n", "module main\n", global: false)
      |> Kernel.<>("""
      fn main() {
      \tprintln(inc(u32(1)))
      }
      """)

    rejected_path = Path.join(dir, "contracted.v")
    File.write!(rejected_path, rejected_src)

    {rejected, status} =
      System.cmd(@v, ["-cc", "gcc", "-prod", "run", rejected_path],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status != 0
    assert rejected =~ "requires"
  end
end
