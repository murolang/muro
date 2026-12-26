defmodule Muro.InitBinTest do
  use ExUnit.Case, async: false

  test "init writes one manifest for each kind of directory" do
    version = Mix.Tasks.Muro.version()

    mix = tmp()
    File.write!(Path.join(mix, "mix.exs"), mix_exs())
    assert cli(mix, ["init"]) == created_exs()
    assert File.read!(Path.join(mix, "muro.exs")) == Muro.Init.manifest_source(version)
    assert File.dir?(Path.join(mix, "priv/muro"))
    refute File.exists?(Path.join(mix, "muro.toml"))

    cargo = tmp()
    File.write!(Path.join(cargo, "Cargo.toml"), cargo_toml())
    assert cli(cargo, ["init"]) =~ "created muro.toml\n"
    assert cli_status(cargo, ["init"]) == 0
    toml = File.read!(Path.join(cargo, "muro.toml"))
    assert toml =~ ~s(muro = "#{version}")
    assert toml =~ ~s(backend = "rust")
    assert toml =~ ~s(target = "src/rounding.rs")
    assert File.dir?(Path.join(cargo, "muro"))
    original = toml

    File.write!(Path.join(cargo, "muro.toml"), String.replace(toml, "rust", "rust # edited"))
    edited = File.read!(Path.join(cargo, "muro.toml"))
    diff = cli(cargo, ["init"])
    assert diff =~ "--- a/muro.toml\n"
    assert diff =~ "+++ b/muro.toml\n"
    assert File.read!(Path.join(cargo, "muro.toml")) == edited
    assert edited != original

    meta = tmp()
    File.write!(Path.join(meta, "Cargo.toml"), cargo_toml())
    assert cli(meta, ["init", "--cargo-metadata"]) =~ "updated Cargo.toml\n"
    cargo_text = File.read!(Path.join(meta, "Cargo.toml"))
    assert cargo_text =~ "[package.metadata.muro]"
    assert cargo_text =~ ~s(backend = "rust")
    refute File.exists?(Path.join(meta, "muro.toml"))
    assert {:ok, manifest} = Muro.Manifest.load(meta)
    assert manifest.source == :cargo

    before = cargo_text
    File.write!(Path.join(meta, "Cargo.toml"), cargo_text <> "\n# hand\n")
    hand = File.read!(Path.join(meta, "Cargo.toml"))
    again = cli(meta, ["init", "--cargo-metadata"])
    assert again =~ "--- a/Cargo.toml\n"
    assert File.read!(Path.join(meta, "Cargo.toml")) == hand
    assert hand != before

    cmake = tmp()
    File.write!(Path.join(cmake, "CMakeLists.txt"), "cmake_minimum_required(VERSION 3.16)\n")
    assert cli(cmake, ["init"]) =~ "created muro.toml\n"
    assert File.read!(Path.join(cmake, "muro.toml")) =~ ~s(backend = "c")

    meson = tmp()
    File.write!(Path.join(meson, "meson.build"), "project('demo', 'c')\n")
    assert File.read!(write_init(meson)) =~ ~s(backend = "c")

    make = tmp()
    File.write!(Path.join(make, "Makefile"), "all:\n")
    assert File.read!(write_init(make)) =~ ~s(backend = "c")

    bare = tmp()
    assert cli(bare, ["init"]) =~ "created muro.toml\n"
    bare_toml = File.read!(Path.join(bare, "muro.toml"))
    assert bare_toml =~ "modules = []"
    refute bare_toml =~ ~s(backend =)
    assert File.dir?(Path.join(bare, "muro"))

    asm = tmp()
    assert cli(asm, ["init", "--backend", "asm"]) =~ "created muro.toml\n"
    asm_toml = File.read!(Path.join(asm, "muro.toml"))
    assert asm_toml =~ ~s(backend = "asm")
    assert asm_toml =~ ~s(target = "src/rounding.s")

    forced = tmp()
    File.write!(Path.join(forced, "mix.exs"), mix_exs())
    assert cli(forced, ["init", "--backend", "asm"]) =~ "created muro.exs\n"
    refute File.exists?(Path.join(forced, "muro.toml"))
    assert File.read!(Path.join(forced, "muro.exs")) =~ "kind: :asm"
  end

  test "init --backend is stored and skills add uses it" do
    version = Mix.Tasks.Muro.version()

    mix = tmp()
    File.write!(Path.join(mix, "mix.exs"), mix_exs())
    assert cli(mix, ["init", "--backend", "asm"]) =~ "created muro.exs\n"
    source = File.read!(Path.join(mix, "muro.exs"))
    assert source =~ "backend: :asm,"
    assert {:ok, manifest} = Muro.Manifest.load(mix)
    assert manifest.backend == :asm

    assert {:ok, _} = Muro.Skills.add(mix)
    agents = File.read!(Path.join(mix, "AGENTS.md"))
    assert agents =~ "muro emit path.muro --backend asm\n"
    refute agents =~ "--backend elixir"

    again = cli(mix, ["init", "--backend", "asm"])
    assert again =~ "--- a/muro.exs\n"
    refute again =~ "-  backend: :asm"
    assert File.read!(Path.join(mix, "muro.exs")) == source

    elixir = tmp()
    File.write!(Path.join(elixir, "mix.exs"), mix_exs())
    assert cli(elixir, ["init", "--backend", "elixir"]) =~ "created muro.exs\n"
    elixir_source = File.read!(Path.join(elixir, "muro.exs"))
    assert elixir_source =~ "backend: :elixir,"
    assert {:ok, %{backend: :elixir}} = Muro.Manifest.load(elixir)
    assert elixir_source != Muro.Init.manifest_source(version)

    js = tmp()
    assert cli(js, ["init", "--backend", "js"]) =~ "created muro.toml\n"
    js_toml = File.read!(Path.join(js, "muro.toml"))
    assert js_toml =~ ~s(backend = "js")
    assert js_toml =~ ~s(target = "src/rounding.mjs")

    forced_js = tmp()
    File.write!(Path.join(forced_js, "mix.exs"), mix_exs())
    assert cli(forced_js, ["init", "--backend", "js"]) =~ "created muro.exs\n"
    js_exs = File.read!(Path.join(forced_js, "muro.exs"))
    assert js_exs =~ "backend: :js,"
    assert js_exs =~ "src/rounding.mjs"
    assert js_exs =~ "kind: :js"
    assert {:ok, %{backend: :js}} = Muro.Manifest.load(forced_js)

    unknown = tmp()
    assert cli_status(unknown, ["init", "--backend", "nope"]) == 1
  end

  test "init --backend otp and mbi are stored and skills add uses them" do
    otp = tmp()
    assert cli(otp, ["init", "--backend", "otp"]) =~ "created muro.toml\n"
    otp_toml = File.read!(Path.join(otp, "muro.toml"))
    assert otp_toml =~ ~s(backend = "otp")
    assert otp_toml =~ ~s(book = "muro/ping.muro")
    assert otp_toml =~ ~s(target = "lib/ping_otp.ex")
    refute otp_toml =~ "rounding.muro"
    assert {:ok, %{backend: :otp}} = Muro.Manifest.load(otp)

    assert {:ok, _} = Muro.Skills.add(otp)
    otp_agents = File.read!(Path.join(otp, "AGENTS.md"))
    assert otp_agents =~ "muro emit path.muro --backend otp\n"
    assert otp_agents =~ ".agents/skills/muro-book/examples/meet.muro"

    forced_otp = tmp()
    File.write!(Path.join(forced_otp, "mix.exs"), mix_exs())
    assert cli(forced_otp, ["init", "--backend", "otp"]) =~ "created muro.exs\n"
    otp_exs = File.read!(Path.join(forced_otp, "muro.exs"))
    assert otp_exs =~ "backend: :otp,"
    assert otp_exs =~ ~s({"priv/muro/ping.muro", "lib/ping_otp.ex", [kind: :otp]})
    refute otp_exs =~ "rounding.muro"
    assert {:ok, %{backend: :otp}} = Muro.Manifest.load(forced_otp)

    mbi = tmp()
    assert cli(mbi, ["init", "--backend", "mbi"]) =~ "created muro.toml\n"
    mbi_toml = File.read!(Path.join(mbi, "muro.toml"))
    assert mbi_toml =~ ~s(backend = "mbi")
    assert mbi_toml =~ ~s(book = "muro/one.muro")
    assert mbi_toml =~ ~s(target = "src/one.mbi")
    refute mbi_toml =~ "rounding.muro"
    assert {:ok, %{backend: :mbi}} = Muro.Manifest.load(mbi)

    assert {:ok, _} = Muro.Skills.add(mbi)
    mbi_agents = File.read!(Path.join(mbi, "AGENTS.md"))
    assert mbi_agents =~ "muro emit path.muro --backend mbi\n"
    assert mbi_agents =~ ".agents/skills/muro-book/examples/half_ok.muro"

    forced_mbi = tmp()
    File.write!(Path.join(forced_mbi, "mix.exs"), mix_exs())
    assert cli(forced_mbi, ["init", "--backend", "mbi"]) =~ "created muro.exs\n"
    mbi_exs = File.read!(Path.join(forced_mbi, "muro.exs"))
    assert mbi_exs =~ "backend: :mbi,"
    assert mbi_exs =~ ~s({"priv/muro/one.muro", "src/one.mbi", [kind: :mbi]})
    refute mbi_exs =~ "rounding.muro"
    assert {:ok, %{backend: :mbi}} = Muro.Manifest.load(forced_mbi)
  end

  test "mix muro.init --backend js stores the entry and refuses an unknown backend" do
    version = Mix.Tasks.Muro.version()
    dir = tmp()
    File.write!(Path.join(dir, "mix.exs"), mix_exs())

    out =
      File.cd!(dir, fn ->
        ExUnit.CaptureIO.capture_io(fn ->
          assert Mix.Tasks.Muro.Init.run(["--backend", "js"]) == :ok
        end)
      end)

    assert out =~ "created muro.exs\n"
    source = File.read!(Path.join(dir, "muro.exs"))
    assert source =~ "backend: :js,"
    assert source =~ ~s(src/rounding.mjs)
    assert source =~ "kind: :js"
    assert {:ok, %{backend: :js, version: ^version}} = Muro.Manifest.load(dir)

    assert_raise Mix.Error, ~r/unknown backend: nope/, fn ->
      File.cd!(dir, fn -> Mix.Tasks.Muro.Init.run(["--backend", "nope"]) end)
    end
  end

  test "init --backend hyphenated test backends write valid muro.toml and Cargo metadata" do
    for {flag, atom, ext} <- [
          {"rust-test", :rust_test, ".rs"},
          {"csharp-test", :csharp_test, ".cs"},
          {"fsharp-test", :fsharp_test, ".fs"}
        ] do
      dir = tmp()
      assert cli(dir, ["init", "--backend", flag]) =~ "created muro.toml\n"
      toml = File.read!(Path.join(dir, "muro.toml"))
      assert toml =~ ~s(backend = "#{flag}")
      assert toml =~ ~s(target = "test/rounding_test#{ext}")
      assert {:ok, %{backend: ^atom}} = Muro.Manifest.load(dir)
      assert cli(dir, ["gen", "--check"]) == "ok\n"

      assert {:ok, _} = Muro.Skills.add(dir)
      agents = File.read!(Path.join(dir, "AGENTS.md"))
      assert agents =~ "muro emit path.muro --backend #{flag}\n"

      cargo = tmp()
      File.write!(Path.join(cargo, "Cargo.toml"), cargo_toml())
      assert cli(cargo, ["init", "--cargo-metadata", "--backend", flag]) =~ "updated Cargo.toml\n"
      cargo_text = File.read!(Path.join(cargo, "Cargo.toml"))
      assert cargo_text =~ ~s(backend = "#{flag}")
      assert {:ok, %{backend: ^atom, source: :cargo}} = Muro.Manifest.load(cargo)
      assert cli(cargo, ["gen", "--check"]) == "ok\n"
    end
  end

  test "muro init --backend family-json returns unknown backend" do
    for name <- ["family-json", "mermaid"] do
      dir = tmp()
      {stdout, stderr, code} = cli_io(dir, ["init", "--backend", name])
      assert code == 1
      assert stdout == ""
      assert stderr =~ "unknown backend: #{name}\n"
      refute File.exists?(Path.join(dir, "muro.toml"))
      refute File.exists?(Path.join(dir, "muro.exs"))
      refute File.dir?(Path.join(dir, "muro"))
    end
  end

  test "init diffs an existing manifest instead of writing a second one" do
    version = Mix.Tasks.Muro.version()

    cargo = tmp()
    File.write!(Path.join(cargo, "Cargo.toml"), cargo_toml())
    assert cli(cargo, ["init"]) =~ "created muro.toml\n"
    toml = File.read!(Path.join(cargo, "muro.toml"))
    cargo_before = File.read!(Path.join(cargo, "Cargo.toml"))
    again = cli(cargo, ["init", "--cargo-metadata"])
    assert again =~ "--- a/muro.toml\n"
    assert again =~ "+++ b/muro.toml\n"
    assert File.read!(Path.join(cargo, "muro.toml")) == toml
    assert File.read!(Path.join(cargo, "Cargo.toml")) == cargo_before
    refute cargo_before =~ "[package.metadata.muro]"

    meta = tmp()
    File.write!(Path.join(meta, "Cargo.toml"), cargo_toml())
    assert cli(meta, ["init", "--cargo-metadata"]) =~ "updated Cargo.toml\n"
    meta_before = File.read!(Path.join(meta, "Cargo.toml"))
    plain = cli(meta, ["init"])
    assert plain =~ "--- a/Cargo.toml\n"
    assert plain =~ "+++ b/Cargo.toml\n"
    refute File.exists?(Path.join(meta, "muro.toml"))
    assert File.read!(Path.join(meta, "Cargo.toml")) == meta_before

    mix = tmp()
    File.write!(Path.join(mix, "mix.exs"), mix_exs())

    File.write!(Path.join(mix, "muro.toml"), """
    muro = "#{version}"
    modules = []
    """)

    toml_before = File.read!(Path.join(mix, "muro.toml"))
    mix_diff = cli(mix, ["init"])
    assert mix_diff =~ "--- a/muro.toml\n"
    assert mix_diff =~ "+++ b/muro.toml\n"
    refute File.exists?(Path.join(mix, "muro.exs"))
    refute File.dir?(Path.join(mix, "priv/muro"))
    assert File.read!(Path.join(mix, "muro.toml")) == toml_before
  end

  test "init --ci github writes the binary workflow and refuses to replace one" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    assert cli(dir, ["init", "--ci", "github"]) =~ "created .github/workflows/muro.yml\n"
    workflow = Path.join(dir, ".github/workflows/muro.yml")
    assert File.read!(workflow) == Muro.Init.binary_workflow(version)
    assert File.read!(workflow) =~ "muro-#{version}-linux-x86_64"
    assert File.read!(workflow) =~ "muro gen --check"
    refute File.read!(workflow) =~ "setup-beam"

    assert cli(dir, ["init", "--ci", "github"]) =~ "--- a/muro.toml\n"
    assert File.read!(workflow) == Muro.Init.binary_workflow(version)
  end

  test "--cargo-metadata outside a Cargo project is an error" do
    dir = tmp()
    assert cli_status(dir, ["init", "--cargo-metadata"]) == 1
    refute File.exists?(Path.join(dir, "muro.toml"))
  end

  defp write_init(dir) do
    assert cli_status(dir, ["init"]) == 0
    Path.join(dir, "muro.toml")
  end

  defp created_exs do
    note = String.trim_trailing(Muro.Init.note())

    """
    created muro.exs
    created priv/muro/
    #{note}
    """
  end

  defp cli(dir, args) do
    {out, code} = run(dir, args)
    assert code == 0, out
    out
  end

  defp cli_status(dir, args) do
    {_out, code} = run(dir, args)
    code
  end

  defp cli_io(dir, args) do
    parent = self()

    stdout =
      File.cd!(dir, fn ->
        ExUnit.CaptureIO.capture_io(fn ->
          stderr =
            ExUnit.CaptureIO.capture_io(:stderr, fn ->
              send(parent, {:code, Muro.CLI.main(args)})
            end)

          send(parent, {:stderr, stderr})
        end)
      end)

    assert_received {:code, code}
    assert_received {:stderr, stderr}
    {stdout, stderr, code}
  end

  defp run(dir, args) do
    parent = self()

    out =
      File.cd!(dir, fn ->
        ExUnit.CaptureIO.capture_io(fn ->
          ExUnit.CaptureIO.capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(args)})
          end)
        end)
      end)

    assert_received {:code, code}
    {out, code}
  end

  defp mix_exs do
    """
    defmodule Tmp.MixProject do
      use Mix.Project
      def project, do: [app: :tmp, version: "0.0.1"]
    end
    """
  end

  defp cargo_toml do
    """
    [package]
    name = "demo"
    version = "0.1.0"
    """
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_init_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
