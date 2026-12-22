defmodule Muro.TomlTest do
  use ExUnit.Case, async: false

  test "muro.toml loads the same manifest shape as muro.exs" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/rounding.muro")

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    fuel = 2000 # rounds
    backend = "rust"

    [[modules]]
    book = "muro/rounding.muro"
    target = "src/rounding.rs"

    [muro_deps.rounding]
    git = "https://example.com/rounding.git"
    tag = "v1"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert manifest.source == :muro_toml
    assert manifest.version == version
    assert manifest.fuel == 2000
    assert manifest.backend == :rust

    assert [%{book: "muro/rounding.muro", target: "src/rounding.rs", module: nil, kind: :rust}] =
             manifest.modules

    assert [dep] = manifest.deps
    assert dep.name == "rounding"
    assert dep.kind == :git
    assert dep.pin == {:tag, "v1"}
    assert dep.source == {:git, "https://example.com/rounding.git", [tag: "v1"]}
  end

  test "backend js is a native entry and an unknown backend is refused" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/rounding.muro")

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    backend = "js"

    [[modules]]
    book = "muro/rounding.muro"
    target = "src/rounding.mjs"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert manifest.backend == :js

    assert [%{book: "muro/rounding.muro", target: "src/rounding.mjs", module: nil, kind: :js}] =
             manifest.modules

    assert {:error, unknown} =
             load(dir, """
             muro = "#{version}"
             backend = "nope"
             modules = []
             """)

    assert unknown =~ "unknown backend \"nope\""
  end

  test "an elixir entry takes an alias string and a native entry omits module" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/rounding.muro")

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"

    [[modules]]
    book = "muro/rounding.muro"
    target = "lib/rounding.ex"
    backend = "elixir"
    module = "MyApp.Billing.Rounding"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert hd(manifest.modules).module == MyApp.Billing.Rounding
    assert hd(manifest.modules).kind == :elixir
  end

  test "a missing backend, a bad extension, and a duplicate header name the entry" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/a.muro")
    write_book(dir, "muro/b.muro")

    assert {:error, missing} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/a.muro"
             target = "src/a.rs"
             """)

    assert missing =~ "muro.toml:"
    assert missing =~ "modules entry 1: missing backend"

    assert {:error, ext} =
             load(dir, """
             muro = "#{version}"
             backend = "rust"

             [[modules]]
             book = "muro/a.muro"
             target = "src/a.c"
             """)

    assert ext =~ "modules entry 1: target for kind :rust must end with .rs"

    assert {:error, dup} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/a.muro"
             target = "src/a.h"
             backend = "elixir"
             module = "A"

             [[modules]]
             book = "muro/b.muro"
             target = "src/a.c"
             backend = "c"
             """)

    assert dup =~ "duplicate target src/a.h (modules entries 1 and 2)"
  end

  test "a javascript target reserves both declaration files" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/a.muro")
    write_book(dir, "muro/b.muro")

    for rel <- ["src/a.d.ts", "src/a.d.mts"] do
      assert {:error, dup} =
               load(dir, """
               muro = "#{version}"

               [[modules]]
               book = "muro/a.muro"
               target = "#{rel}"
               backend = "elixir"
               module = "A"

               [[modules]]
               book = "muro/b.muro"
               target = "src/a.mjs"
               backend = "js"
               """)

      assert dup =~ "duplicate target #{rel} (modules entries 1 and 2)"
    end
  end

  test "a python target reserves the pyi beside it" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/a.muro")
    write_book(dir, "muro/b.muro")

    assert {:error, dup} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/a.muro"
             target = "src/a.pyi"
             backend = "elixir"
             module = "A"

             [[modules]]
             book = "muro/b.muro"
             target = "src/a.py"
             backend = "python"
             """)

    assert dup =~ "duplicate target src/a.pyi (modules entries 1 and 2)"
  end

  test "c_prefix is stored for a c entry and refused for another backend" do
    dir = tmp()
    write_book(dir, "muro/one.muro")
    version = Mix.Tasks.Muro.version()

    assert {:ok, manifest} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/one.muro"
             target = "src/one.c"
             backend = "c"
             c_prefix = "admit_"
             """)

    assert [%{kind: :c, c_prefix: "admit_"}] = manifest.modules

    assert {:error, other} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/one.muro"
             target = "src/one.rs"
             backend = "rust"
             c_prefix = "admit_"
             """)

    assert other =~ "c_prefix: is only valid for kind: :c"

    assert {:error, bad} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "muro/one.muro"
             target = "src/one.c"
             backend = "c"
             c_prefix = "1bad"
             """)

    assert bad =~ "c_prefix: must be a C identifier prefix"
  end

  test "paths outside the project and a book that is missing are refused" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()

    assert {:error, outside} =
             load(dir, """
             muro = "#{version}"
             backend = "c"

             [[modules]]
             book = "../outside.muro"
             target = "src/a.c"
             """)

    assert outside =~ "modules entry 1: book is outside the project"

    assert {:error, missing} =
             load(dir, """
             muro = "#{version}"
             backend = "c"

             [[modules]]
             book = "muro/missing.muro"
             target = "src/a.c"
             """)

    assert missing =~ "modules entry 1: missing book muro/missing.muro"
  end

  test "the subset refuses what it does not understand and names the line" do
    dir = tmp()

    assert {:error, message} =
             load(dir, """
             muro = "0.0.1"
             fuel = 1.5
             modules = []
             """)

    assert message =~ "muro.toml:2:"

    assert {:error, dotted} =
             load(dir, """
             muro = "0.0.1"
             a.b = 1
             modules = []
             """)

    assert dotted =~ "muro.toml:2:"

    assert {:error, inline} =
             load(dir, """
             muro = "0.0.1"
             modules = []
             point = { x = 1 }
             """)

    assert inline =~ "muro.toml:3:"
  end

  test "Cargo.toml metadata loads, and both files together name both" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "muro/rounding.muro")

    File.write!(Path.join(dir, "Cargo.toml"), """
    [package]
    name = "demo"
    version = "0.1.0"
    description = "keep [package.metadata.muro] inside this string"

    [package.metadata.muro]
    muro = "#{version}"
    backend = "rust"
    modules = []

    [dependencies]
    serde = "1"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert manifest.source == :cargo
    assert manifest.backend == :rust
    assert manifest.modules == []

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "#{version}"
    modules = []
    """)

    assert {:error, both} = Muro.Manifest.load(dir)
    assert both =~ "muro.toml"
    assert both =~ "[package.metadata.muro] in Cargo.toml"
    assert both =~ "both define a manifest"

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: []
    ]
    """)

    assert {:error, three} = Muro.Manifest.load(dir)
    assert three =~ "muro.exs"
    assert three =~ "muro.toml"
    assert three =~ "[package.metadata.muro] in Cargo.toml"
    assert three =~ "all define a manifest"
  end

  test "quoted Cargo headers and their multiline values are skipped" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()

    text = """
    [package]
    name = "demo"
    version = "0.1.0"

    [target.'cfg(unix)'.dependencies]
    libc = "0.2"
    note = '''
    [package.metadata.muro]
    muro = "not-this"
    '''
    flags = [
      "[also not a header]",
      "one",
    [package.metadata.muro]
    muro = "not-this"
    modules = []
    ]

    [target."x86_64-pc-windows-msvc".dependencies]
    windows-sys = { version = "0.52", features = [
      "Win32_Foundation",
    ] }

    [package.metadata.muro]
    muro = "#{version}"
    backend = "rust"
    modules = []
    """

    File.write!(Path.join(dir, "Cargo.toml"), text)
    assert Muro.Toml.cargo_metadata?(text)
    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert manifest.source == :cargo
    assert manifest.backend == :rust
    assert manifest.modules == []
  end

  test "a literal-quoted Cargo header after the muro table is skipped" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(dir, "Cargo.toml"), """
    [package]
    name = "demo"
    version = "0.1.0"

    [package.metadata.muro]
    muro = "#{version}"
    backend = "rust"
    modules = []
    [target.'cfg(unix)'.dependencies]
    libc = "0.2"

    [target."x86_64-pc-windows-msvc".dependencies]
    windows-sys = "0.52"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert manifest.source == :cargo
    assert manifest.backend == :rust
    assert manifest.modules == []
  end

  test "the muro table still refuses a literal string and a quoted header" do
    dir = tmp()

    assert {:error, literal} =
             load(dir, """
             muro = "0.0.1"
             name = 'nope'
             modules = []
             """)

    assert literal =~ "literal strings are not supported"

    assert {:error, header} =
             load(dir, """
             muro = "0.0.1"
             modules = []

             ['quoted']
             """)

    assert header =~ "expected a table name"

    cargo = tmp()
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(cargo, "Cargo.toml"), """
    [package.metadata.muro]
    muro = "#{version}"
    modules = []

    [package.metadata.muro.'child']
    x = 1
    """)

    assert {:error, child} = Muro.Manifest.load(cargo)
    assert child =~ "expected a table name"
  end

  test "a Cargo.toml without the muro table is not a manifest root" do
    dir = tmp()

    File.write!(Path.join(dir, "Cargo.toml"), """
    [package]
    name = "demo"
    version = "0.1.0"
    """)

    assert Muro.Manifest.manifest_name(dir) == nil
    assert {:error, message} = Muro.Manifest.load(dir)
    assert message =~ "muro.exs"
    assert message =~ "muro.toml"
    assert message =~ ":muro"
  end

  test "find_root climbs to muro.toml" do
    dir = tmp()
    File.mkdir_p!(Path.join(dir, "src"))

    File.write!(Path.join(dir, "muro.toml"), """
    muro = "0.0.1"
    modules = []
    """)

    assert Muro.Manifest.find_root(Path.join(dir, "src/a.rs")) == Muro.Manifest.canonical(dir)
  end

  test "an exunit impl string names the module, and pytest and rust-test keep strings (#300)" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "priv/muro/rounding.muro")
    write_book(dir, "priv/muro/half.muro")
    write_book(dir, "priv/muro/third.muro")
    write_book(dir, "priv/muro/fourth.muro")
    write_book(dir, "priv/muro/fifth.muro")

    assert {:ok, manifest} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "priv/muro/rounding.muro"
             target = "test/muro/rounding_test.exs"
             module = "MyApp.Muro.RoundingTest"
             backend = "exunit"
             impl = "MyApp.Muro.Rounding"

             [[modules]]
             book = "priv/muro/half.muro"
             target = "test/muro/half_test.exs"
             module = "MyApp.Muro.HalfTest"
             backend = "exunit"
             impl = "Elixir.MyApp.Muro.Half"

             [[modules]]
             book = "priv/muro/third.muro"
             target = "tests/test_third.py"
             backend = "pytest"
             impl = "tests._third_impl"

             [[modules]]
             book = "priv/muro/fourth.muro"
             target = "tests/fourth.rs"
             backend = "rust-test"
             impl = "crate::fourth"

             [[modules]]
             book = "priv/muro/fifth.muro"
             target = "tests/fifth.cs"
             backend = "csharp-test"
             impl = "Host.Rounding"
             """)

    assert [rounding, half, third, fourth, fifth] = manifest.modules
    assert rounding.kind == :exunit
    assert rounding.module == MyApp.Muro.RoundingTest
    assert rounding.impl == MyApp.Muro.Rounding
    assert half.impl == MyApp.Muro.Half
    assert third.kind == :pytest
    assert third.impl == "tests._third_impl"
    assert fourth.kind == :rust_test
    assert fourth.impl == "crate::fourth"
    assert fifth.kind == :csharp_test
    assert fifth.impl == "Host.Rounding"

    # A top-level backend is the kind the impl is read for.
    assert {:ok, defaulted} =
             load(dir, """
             muro = "#{version}"
             backend = "exunit"

             [[modules]]
             book = "priv/muro/rounding.muro"
             target = "test/muro/rounding_test.exs"
             module = "MyApp.Muro.RoundingTest"
             impl = "MyApp.Muro.Rounding"
             """)

    assert [%{kind: :exunit, impl: MyApp.Muro.Rounding}] = defaulted.modules

    for bad <- ["myapp.Rounding", "MyApp.Muro.", "MyApp::Rounding", "", "MyApp.muro_x"] do
      assert {:error, message} =
               load(dir, """
               muro = "#{version}"

               [[modules]]
               book = "priv/muro/rounding.muro"
               target = "test/muro/rounding_test.exs"
               module = "MyApp.Muro.RoundingTest"
               backend = "exunit"
               impl = "#{bad}"
               """)

      assert message =~ "muro.toml:8: modules entry 1: impl is not an alias, got: #{inspect(bad)}"
    end

    assert {:error, typed} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "priv/muro/rounding.muro"
             target = "test/muro/rounding_test.exs"
             module = "MyApp.Muro.RoundingTest"
             backend = "exunit"
             impl = 1
             """)

    assert typed =~ "modules entry 1: impl must be a string"

    # An elixir entry still refuses impl, with the manifest's own message.
    assert {:error, kind} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "priv/muro/rounding.muro"
             target = "lib/rounding.ex"
             module = "MyApp.Muro.Rounding"
             backend = "elixir"
             impl = "MyApp.Muro.Impl"
             """)

    assert kind =~ "modules entry 1: impl: is only valid for kind: :exunit"
  end

  test "Cargo.toml metadata reads an exunit impl string as the module (#300)" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "priv/muro/rounding.muro")

    File.write!(Path.join(dir, "Cargo.toml"), """
    [package]
    name = "rounding"
    version = "0.1.0"

    [package.metadata.muro]
    muro = "#{version}"

    [[package.metadata.muro.modules]]
    book = "priv/muro/rounding.muro"
    target = "test/muro/rounding_test.exs"
    module = "MyApp.Muro.RoundingTest"
    backend = "exunit"
    impl = "MyApp.Muro.Rounding"
    """)

    assert {:ok, manifest} = Muro.Manifest.load(dir)
    assert [%{kind: :exunit, impl: MyApp.Muro.Rounding}] = manifest.modules
  end

  test "namespace is accepted on csharp-test and fsharp-test, validated, and module is rejected" do
    dir = tmp()
    version = Mix.Tasks.Muro.version()
    write_book(dir, "priv/muro/a.muro")
    write_book(dir, "priv/muro/b.muro")

    assert {:ok, manifest} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/ATests.cs"
             backend = "csharp-test"
             namespace = "Acme.Core"

             [[modules]]
             book = "priv/muro/b.muro"
             target = "tests/BTests.fs"
             backend = "fsharp-test"
             namespace = "Acme.``class``"
             """)

    assert [cs, fs] = manifest.modules
    assert cs.kind == :csharp_test
    assert cs.namespace == "Acme.Core"
    assert fs.kind == :fsharp_test
    assert fs.namespace == "Acme.``class``"

    # Top-level backend also applies to namespace and module checks.
    assert {:ok, defaulted} =
             load(dir, """
             muro = "#{version}"
             backend = "csharp-test"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/ATests.cs"
             namespace = "Acme.Top"
             """)

    assert [%{kind: :csharp_test, namespace: "Acme.Top"}] = defaulted.modules

    assert {:error, non_string} =
             load(dir, """
             muro = "#{version}"
             backend = "csharp-test"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/ATests.cs"
             namespace = 42
             """)

    assert non_string =~ "muro.toml:7: modules entry 1: namespace must be a string"

    assert {:error, bad_cs} =
             load(dir, """
             muro = "#{version}"
             backend = "csharp-test"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/ATests.cs"
             namespace = "class"
             """)

    assert bad_cs =~ "modules entry 1: namespace must be a C# namespace name"

    assert {:error, bad_fs} =
             load(dir, """
             muro = "#{version}"
             backend = "fsharp-test"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/ATests.fs"
             namespace = "params"
             """)

    assert bad_fs =~ "modules entry 1: namespace must be an F# namespace name"

    assert {:error, wrong_kind} =
             load(dir, """
             muro = "#{version}"

             [[modules]]
             book = "priv/muro/a.muro"
             target = "tests/a.rs"
             backend = "rust-test"
             namespace = "Acme"
             """)

    assert wrong_kind =~
             "modules entry 1: namespace: is only valid for kind: :csharp_test or kind: :fsharp_test"

    for {backend, kind, ext, mod_val} <- [
          {"csharp-test", :csharp_test, ".cs", "Ignored.Mod"},
          {"csharp-test", :csharp_test, ".cs", "not_alias"},
          {"fsharp-test", :fsharp_test, ".fs", "Ignored.Mod"},
          {"fsharp-test", :fsharp_test, ".fs", "not_alias"}
        ] do
      assert {:error, mod_err} =
               load(dir, """
               muro = "#{version}"
               backend = "#{backend}"

               [[modules]]
               book = "priv/muro/a.muro"
               target = "tests/A#{ext}"
               module = "#{mod_val}"
               """)

      assert mod_err =~
               "muro.toml:7: modules entry 1: module is not valid for kind: #{inspect(kind)}; use namespace instead",
             mod_err
    end
  end

  defp load(dir, text) do
    File.write!(Path.join(dir, "muro.toml"), text)
    Muro.Manifest.load(dir)
  end

  defp write_book(dir, rel) do
    path = Path.join(dir, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, "def one : run Nat := 0\n")
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_toml_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
