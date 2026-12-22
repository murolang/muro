defmodule Muro.Init do
  @moduledoc """
  Create `muro.exs` and `priv/muro/` for `mix muro.init`.

  The manifest pins `muro:` to the running version and leaves
  `modules:` empty, with one commented example entry. An existing
  `muro.exs`, or a `:muro` key already in `mix.exs`, is left untouched.

  `ci: :github` also writes `.github/workflows/muro.yml`. The job sets
  up Elixir and OTP, installs this version of the archive from Hex, and
  runs `mix muro.gen --check`. The install line is

      mix archive.install hex muro <version> --force

  The version is the one in the manifest. `--force` skips the install
  question.

  Init prints a note. `muro skills add` writes the agent index into
  `AGENTS.md` and the skills under `.agents/skills/`. Init does not
  write those files.
  """

  @elixir "1.20.4"
  @otp "29.1"

  @doc """
  Write the manifest under `root`.

  `ci` is `nil` or `:github`, or `opts` is a keyword list of
  `ci:` and `backend:`. With no backend the manifest omits that key.
  Returns `{:ok, lines, note}` or `{:error, message}`. `lines` names
  each file that was created.
  """
  def write(root, version, ci \\ nil)

  def write(root, version, ci)
      when is_binary(root) and is_binary(version) and ci in [nil, :github] do
    write(root, version, ci: ci)
  end

  def write(root, version, opts)
      when is_binary(root) and is_binary(version) and is_list(opts) do
    root = Path.expand(root)
    ci = Keyword.get(opts, :ci)
    backend = Keyword.get(opts, :backend)
    exs = Path.join(root, "muro.exs")
    workflow = Path.join(root, ".github/workflows/muro.yml")
    has_exs = File.regular?(exs)
    has_mix = match?({:ok, _value}, Muro.Manifest.mix_config(root))

    cond do
      ci not in [nil, :github] ->
        {:error, "unknown --ci #{inspect(ci)}; expected github"}

      has_exs and has_mix ->
        {:error,
         "refusing to overwrite an existing manifest: muro.exs and the :muro key in mix.exs"}

      has_exs ->
        {:error, "refusing to overwrite an existing manifest: muro.exs"}

      has_mix ->
        {:error, "refusing to overwrite an existing manifest: the :muro key in mix.exs"}

      ci == :github and File.regular?(workflow) ->
        {:error, "refusing to overwrite .github/workflows/muro.yml"}

      true ->
        File.mkdir_p!(Path.join(root, "priv/muro"))
        File.write!(exs, mix_manifest(version, backend))

        lines = ["created muro.exs", "created priv/muro/"]

        lines =
          if ci == :github do
            File.mkdir_p!(Path.dirname(workflow))
            File.write!(workflow, workflow(version))
            lines ++ ["created .github/workflows/muro.yml"]
          else
            lines
          end

        {:ok, lines, note()}
    end
  end

  @doc "The `muro.exs` init writes, pinned to `version`."
  def manifest_source(version) when is_binary(version) do
    """
    [
      muro: "#{version}",
      modules: [
        # {"priv/muro/rounding.muro", MyApp.Billing.Rounding, "lib/my_app/billing/rounding.ex"}
      ]
    ]
    """
  end

  @doc """
  The GitHub Actions workflow `mix muro.init --ci github` writes.

  Elixir #{@elixir} and OTP #{@otp} match this repository's `mise.toml`.
  """
  def workflow(version) when is_binary(version) do
    """
    name: muro

    on:
      push:
      pull_request:

    permissions:
      contents: read

    jobs:
      check:
        name: mix muro.gen --check
        runs-on: ubuntu-latest
        steps:
          - uses: actions/checkout@v5

          - uses: erlef/setup-beam@v1
            with:
              elixir-version: "#{@elixir}"
              otp-version: "#{@otp}"

          - name: Install the muro archive
            run: mix archive.install hex muro #{version} --force

          - name: Check generated modules
            run: mix muro.gen --check
    """
  end

  @doc """
  The note init prints. The caller pastes it into the project's
  agent instructions. Init does not write `AGENTS.md` or the skill
  files.
  """
  def note do
    """
    Generated files are not edited by hand. The .muro file is the source. Run mix muro.gen after changing it.
    Run `muro skills add` to write the agent index into AGENTS.md and the skills under .agents/skills/.
    """
  end

  @doc """
  What `muro init` writes.

  Looks at `root` and does one thing: a Mix project gets `muro.exs`
  and `priv/muro/`, a Cargo project gets `muro.toml` and `muro/`
  (or `[package.metadata.muro]` with `cargo_metadata: true`), a
  C project gets `muro.toml` and `muro/`, and anything else gets a
  minimal `muro.toml` and `muro/`. `backend` overrides the example
  and is stored as the manifest's top-level backend.
  An existing manifest is left in place, wherever it lives:
  `muro.exs`, `muro.toml`, or `[package.metadata.muro]`. The
  return is `{:ok, lines, note}`, `{:diff, text}`, or
  `{:error, message}`. The diff is the existing file, in that
  file's format. A second manifest is not created.
  """
  def scaffold(root, version, opts \\ [])

  def scaffold(root, version, opts)
      when is_binary(root) and is_binary(version) and is_list(opts) do
    root = Path.expand(root)
    ci = Keyword.get(opts, :ci)
    cargo? = Keyword.get(opts, :cargo_metadata, false)
    override = Keyword.get(opts, :backend)
    explicit? = not is_nil(override)
    detected = detect(root)
    backend = override || detected.backend

    cond do
      cargo? and detected.kind != :cargo ->
        {:error, "--cargo-metadata applies to a directory with Cargo.toml"}

      ci not in [nil, :github] ->
        {:error, "unknown --ci #{ci}; expected github"}

      true ->
        place(root, version, detected.kind, backend, ci, cargo?, explicit?)
    end
  end

  @doc "The `muro.toml` init writes, pinned to `version`."
  def toml_source(version, backend \\ nil)

  def toml_source(version, nil) when is_binary(version) do
    """
    muro = "#{version}"

    # [[modules]]
    # book = "muro/rounding.muro"
    # target = "src/rounding.rs"

    modules = []
    """
  end

  def toml_source(version, backend) when is_binary(version) and is_atom(backend) do
    {target, module} = example_paths(backend)

    module_line =
      if module do
        "# module = \"#{module}\"\n"
      else
        ""
      end

    """
    muro = "#{version}"
    backend = "#{toml_backend(backend)}"

    # [[modules]]
    # book = "muro/#{example_book(backend)}"
    # target = "#{target}"
    #{module_line}modules = []
    """
  end

  @doc """
  The `[package.metadata.muro]` block `--cargo-metadata` appends.
  """
  def cargo_block(version, backend) when is_binary(version) do
    {target, module} = example_paths(backend || :rust)

    backend_line =
      if backend do
        "backend = \"#{toml_backend(backend)}\"\n"
      else
        ""
      end

    module_line =
      if module do
        "# module = \"#{module}\"\n"
      else
        ""
      end

    """
    [package.metadata.muro]
    muro = "#{version}"
    #{backend_line}modules = []

    # [[package.metadata.muro.modules]]
    # book = "muro/#{example_book(backend || :rust)}"
    # target = "#{target}"
    #{module_line}
    """
  end

  @doc """
  The GitHub Actions workflow `muro init --ci github` writes.

  The job installs the self-contained `muro` binary at `version` and
  runs `muro gen --check`.
  """
  def binary_workflow(version) when is_binary(version) do
    """
    name: muro

    on:
      push:
      pull_request:

    permissions:
      contents: read

    jobs:
      check:
        name: muro gen --check
        runs-on: ubuntu-latest
        steps:
          - uses: actions/checkout@v5

          - name: Install muro #{version}
            run: |
              curl -fsSL -o muro "https://github.com/murolang/muro/releases/download/v#{version}/muro-#{version}-linux-x86_64"
              chmod +x muro
              sudo mv muro /usr/local/bin/muro

          - name: Check generated modules
            run: muro gen --check
    """
  end

  @doc "A unified diff of `current` and `proposed`, labeled `path`."
  def diff(path, current, proposed) when is_binary(path) do
    Muro.Diff.unified(path, current, proposed)
  end

  @doc "The backend `muro init` would pick for `root`, before an override."
  def detect_backend(root) when is_binary(root) do
    detect(Path.expand(root)).backend
  end

  defp place(root, version, kind, backend, ci, cargo?, explicit?) do
    case located(root, kind, cargo?) do
      nil ->
        write_new(root, version, kind, backend, ci, cargo?, explicit?)

      {:file, rel, current} ->
        {:diff, diff(rel, current, proposed_for(rel, version, backend, explicit?))}

      {:cargo, current} ->
        {:diff, diff("Cargo.toml", current, proposed_cargo(current, version, backend))}
    end
  end

  defp write_new(root, version, kind, backend, ci, cargo?, explicit?) do
    workflow = Path.join(root, ".github/workflows/muro.yml")

    if ci == :github and File.regular?(workflow) do
      {:error, "refusing to overwrite .github/workflows/muro.yml"}
    else
      lines = write_manifest(root, version, kind, backend, cargo?, explicit?)

      lines =
        if ci == :github do
          File.mkdir_p!(Path.dirname(workflow))
          File.write!(workflow, binary_workflow(version))
          lines ++ ["created .github/workflows/muro.yml"]
        else
          lines
        end

      {:ok, lines, note()}
    end
  end

  defp write_manifest(root, version, :mix, backend, _cargo?, explicit?) do
    File.mkdir_p!(Path.join(root, "priv/muro"))
    File.write!(Path.join(root, "muro.exs"), mix_source(version, backend, explicit?))
    ["created muro.exs", "created priv/muro/"]
  end

  defp write_manifest(root, version, :cargo, backend, true, _explicit?) do
    path = Path.join(root, "Cargo.toml")
    current = File.read!(path)
    File.write!(path, append_block(current, cargo_block(version, backend)))
    File.mkdir_p!(Path.join(root, "muro"))
    ["updated Cargo.toml", "created muro/"]
  end

  defp write_manifest(root, version, _kind, backend, _cargo?, _explicit?) do
    File.mkdir_p!(Path.join(root, "muro"))
    File.write!(Path.join(root, "muro.toml"), toml_source(version, backend))
    ["created muro.toml", "created muro/"]
  end

  # A Mix project with no override keeps the historical `muro.exs`, which
  # omits `backend`. `--backend`, including `--backend elixir`, stores the key.
  defp mix_source(version, backend, explicit?) do
    if explicit? or backend not in [nil, :elixir] do
      exs_source(version, backend)
    else
      manifest_source(version)
    end
  end

  defp proposed_for("muro.exs", version, backend, explicit?) do
    mix_source(version, backend, explicit?)
  end

  defp proposed_for("muro.toml", version, backend, _explicit?), do: toml_source(version, backend)

  defp proposed_cargo(current, version, backend) do
    block = cargo_block(version, backend)

    if muro_header?(current) do
      replace_cargo_section(current, block)
    else
      append_block(current, block)
    end
  end

  # The file this invocation would write, if that file is already a
  # manifest. Otherwise any manifest already in the directory. Writing
  # when another location is occupied would leave two.
  defp located(root, kind, cargo?) do
    case destination(root, kind, cargo?) do
      nil -> other_manifest(root)
      found -> found
    end
  end

  defp destination(root, :mix, _cargo?), do: file_existing(root, "muro.exs")

  defp destination(root, :cargo, true) do
    cargo_manifest(root)
  end

  defp destination(root, :cargo, false), do: file_existing(root, "muro.toml")
  defp destination(root, _kind, _cargo?), do: file_existing(root, "muro.toml")

  defp other_manifest(root) do
    cond do
      found = file_existing(root, "muro.exs") -> found
      found = file_existing(root, "muro.toml") -> found
      true -> cargo_manifest(root)
    end
  end

  defp cargo_manifest(root) do
    path = Path.join(root, "Cargo.toml")

    if File.regular?(path) do
      text = File.read!(path)
      if Muro.Toml.cargo_metadata?(text), do: {:cargo, text}, else: nil
    else
      nil
    end
  end

  defp file_existing(root, rel) do
    path = Path.join(root, rel)
    if File.regular?(path), do: {:file, rel, File.read!(path)}, else: nil
  end

  defp detect(root) do
    cond do
      File.regular?(Path.join(root, "mix.exs")) ->
        %{kind: :mix, backend: :elixir}

      File.regular?(Path.join(root, "Cargo.toml")) ->
        %{kind: :cargo, backend: :rust}

      File.regular?(Path.join(root, "CMakeLists.txt")) or
        File.regular?(Path.join(root, "meson.build")) or
          File.regular?(Path.join(root, "Makefile")) ->
        %{kind: :c, backend: :c}

      true ->
        %{kind: :bare, backend: nil}
    end
  end

  defp toml_backend(backend) when is_atom(backend) do
    backend |> Atom.to_string() |> String.replace("_", "-")
  end

  defp example_book(:otp), do: "ping.muro"
  defp example_book(:go), do: "ping.muro"
  defp example_book(:mbi), do: "one.muro"
  defp example_book(_backend), do: "rounding.muro"

  defp example_paths(:elixir), do: {"lib/my_app/billing/rounding.ex", "MyApp.Billing.Rounding"}
  defp example_paths(:exunit), do: {"test/rounding_test.exs", "MyApp.Billing.RoundingTest"}
  defp example_paths(:pytest), do: {"test/rounding_test.py", nil}
  defp example_paths(:rust_test), do: {"test/rounding_test.rs", nil}
  defp example_paths(:csharp_test), do: {"test/rounding_test.cs", nil}
  defp example_paths(:fsharp_test), do: {"test/rounding_test.fs", nil}

  defp example_paths(:fsm),
    do: {"lib/my_app/billing/rounding_fsm.ex", "MyApp.Billing.RoundingFsm"}

  defp example_paths(:c), do: {"src/rounding.c", nil}
  defp example_paths(:rust), do: {"src/rounding.rs", nil}
  defp example_paths(:rattle), do: {"src/rounding.rt", nil}
  defp example_paths(:zig), do: {"src/rounding.zig", nil}
  defp example_paths(:asm), do: {"src/rounding.s", nil}
  defp example_paths(:js), do: {"src/rounding.mjs", nil}
  defp example_paths(:python), do: {"src/rounding.py", nil}
  defp example_paths(:go), do: {"src/ping.go", nil}
  defp example_paths(:v), do: {"src/rounding.v", nil}
  defp example_paths(:cobol), do: {"src/rounding.cob", nil}
  defp example_paths(:otp), do: {"lib/ping_otp.ex", nil}
  defp example_paths(:mbi), do: {"src/one.mbi", nil}
  defp example_paths(nil), do: {"src/rounding.rs", nil}

  # No backend keeps the historical `muro.exs`, which omits the key.
  # `write/2` and `write/3` with `nil` or `:github` stay on that text.
  defp mix_manifest(version, nil), do: manifest_source(version)
  defp mix_manifest(version, backend), do: exs_source(version, backend)

  defp exs_source(version, backend) do
    {target, module} = example_paths(backend)

    entry =
      if module do
        ~s|# {"priv/muro/#{example_book(backend)}", #{module}, "#{target}", [kind: :#{backend}]}|
      else
        ~s|# {"priv/muro/#{example_book(backend)}", "#{target}", [kind: :#{backend}]}|
      end

    """
    [
      muro: "#{version}",
      backend: :#{backend},
      modules: [
        #{entry}
      ]
    ]
    """
  end

  defp append_block(current, block) do
    sep = if current == "" or String.ends_with?(current, "\n"), do: "", else: "\n"
    extra = if String.ends_with?(current, "\n\n") or current == "", do: "", else: "\n"
    current <> sep <> extra <> block
  end

  defp muro_header?(text) do
    text
    |> String.split("\n")
    |> Enum.any?(&muro_header_line?/1)
  end

  defp muro_header_line?(line) do
    line
    |> String.trim()
    |> String.match?(~r/^\[\[?package\.metadata\.muro(\.|\]|\])/)
  end

  defp outside_header?(line) do
    trimmed = String.trim(line)
    String.starts_with?(trimmed, "[") and not muro_header_line?(line)
  end

  defp replace_cargo_section(text, block) do
    lines = String.split(text, "\n")
    start = Enum.find_index(lines, &muro_header_line?/1)
    {prefix, rest} = Enum.split(lines, start)
    tail = Enum.drop(rest, 1)
    {section, suffix} = Enum.split_while(tail, &(not outside_header?(&1)))
    _ = section
    block_lines = block |> String.trim_trailing("\n") |> String.split("\n")
    body = prefix ++ block_lines ++ suffix
    joined = Enum.join(body, "\n")
    if String.ends_with?(text, "\n"), do: joined <> "\n", else: joined
  end
end
