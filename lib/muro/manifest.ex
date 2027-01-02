defmodule Muro.Manifest do
  @moduledoc """
  The project manifest for `mix muro.gen`.

  A manifest is `muro.exs` at the project root, evaluated with
  `Code.eval_file/1` as a keyword list, a `:muro` key in the
  `mix.exs` project config when that Mix project is the root,
  `muro.toml`, or `[package.metadata.muro]` in `Cargo.toml`.
  `muro.toml` is the manifest for a project without `mix.exs`.
  The TOML subset is `Muro.Toml`. If more than one of these defines
  a manifest, loading stops and names each of them.

  Keys:

    * `muro:` — required version string. `mix muro.gen` runs only
      when it equals the running version.
    * `fuel:` — optional positive integer. The default is
      `Muro.Check.default_fuel/0`, the fuel `mix muro.check` uses.
    * `modules:` — required list of `{book_path, module, target_path}`
      or `{book_path, module, target_path, opts}`. Paths are relative
      to the project root. The module is an alias atom
      (`MyApp.Billing.Rounding`). A 3-tuple is an Elixir module.
      `opts` is a keyword list: `kind: :elixir` (the default),
      `kind: :exunit`, `kind: :pytest`, `kind: :rust_test`,
      `kind: :csharp_test`, `kind: :fsharp_test`,
      `kind: :c`, `kind: :rust`, `kind: :rust_runtime`, `kind: :rattle`, `kind: :rattle_runtime`, `kind: :zig`, `kind: :asm`, `kind: :otp`,
      `kind: :js`, `kind: :python`, `kind: :go`, `kind: :v`, `kind: :cobol`, `kind: :mbi`,
      `kind: :family_json`,
      or `kind: :mermaid`.
      For `:exunit`, an optional `impl:` alias is the implementation
      the suite tests by default. For `:pytest`, `impl:` is a Python
      module name. A `:pytest` entry on a book with a session, a
      choreography, or a keyed family also emits the order checker
      and one order test per protocol. The header comment and the
      target rules are unchanged. `checker:` is only valid for
      `:pytest`. It is a relative path ending in `.py`. That file is
      the order checker, and it imports only the standard library.
      The test file imports it. Each directory and the file stem is a
      Python identifier and not a keyword. `pkg/order/__init__.py` is
      the module `pkg.order`. `__init__.py` at the project root is
      refused. The path is not the test target. In `muro.toml` the
      key is `checker`. Omitted, the checker stays in the test file.
      For `:rust_test`, `impl:` is a Rust path. For
      `:csharp_test`, `impl:` is a C# type name and an optional
      `namespace:` is a C# namespace name (emitting `namespace NAME;`).
      For `:fsharp_test`, `impl:` is an F# module name and an optional
      `namespace:` is an F# namespace name (emitting
      `module NAME.<stem>Tests`). An optional
      `imports:` boolean is valid for all five.
      `imports: true` collects closed equations from the files that
      book imports directly. The default is `false`. `imports:` on an
      `:elixir` entry is an error. `namespace:` on any kind other than
      `:csharp_test` or `:fsharp_test` is an error, and setting
      `module` on a `:csharp_test` or `:fsharp_test` entry is an error.
      `kind: :rust_runtime` writes the Rust runtime as one module
      (`Muro.Emit.Rust.runtime_source/0`), and `kind: :rattle_runtime`
      writes the Rattle runtime (`Muro.Emit.Rattle.runtime_source/0`).
      The book is read for the gen header only. `runtime:` is only valid
      for `kind: :rust` or `kind: :rattle`. It is a
      path such as `"crate::muro_rt"`, and that book is then
      `use crate::muro_rt::*;` in place of its own copy of the runtime,
      so books that name the same path share `muro__slice` and the other
      runtime types. Omitted, the file is self-contained. In
      `muro.toml` the entry's `backend` is `rust-runtime` or
      `rattle-runtime`, and the key is `runtime`. The last segment of
      the path is not `crate`, `self`, `super`, or `Self`.
      `c_prefix:` is only valid for `kind: :c`. It is a C identifier,
      including the separator (`admit_`), prepended to every run and
      to that book's session entry points. Omitted, those names stay
      the source spellings. In `muro.toml` the key is `c_prefix`.

  A book or a target that leaves the project root is refused, and so
  is a missing book, a duplicate target, a module that is not an
  alias atom, an unknown option, an unknown kind, `impl:` on an
  entry that is not `:exunit`, `:pytest`, `:rust_test`, `:csharp_test`, or `:fsharp_test`,
  or `imports:` on an entry that is not one of those five. `imports:` must be a
  boolean. A pytest `impl:` must be a Python module name. A Rust test
  `impl:` must be a Rust path. A C# test `impl:` must be a C# type name. An F# test
  `impl:` must be an F# module name. Two
  pytest entries whose book stems fold to one `MURO_IMPL_` variable
  are refused. `foo-bar.muro` and `foo_bar.muro` are both
  `MURO_IMPL_FOO_BAR`.

  `module` is required for `:elixir` and `:exunit`. A
  `:c`, `:rust`, `:rust_runtime`, `:rattle`, `:rattle_runtime`, `:zig`, `:asm`, `:js`, `:python`, `:go`, `:v`, `:cobol`, `:otp`, `:mbi`, `:pytest`, `:rust_test`,
  `:csharp_test`, `:fsharp_test`, `:family_json`, or `:mermaid`
  entry may omit it. The target then ends with `.c`, `.rs`, `.rt`, `.zig`,
  `.s`, `.mjs`, `.py`, `.go`, `.v`, `.cob`, `.ex`, `.mbi`, `.cs`, `.fs`, `.json`, or `.mmd`. A `:rust` target and a `:rust_test` target
  both end in `.rs`. A `:python` target and a `:pytest` target both end in `.py`. The kind tells them apart. A `:c` target also reserves the `.h`
  written beside it, a `:js` target reserves the `.d.ts` and the `.d.mts`, and a `:python` target reserves the `.pyi`.
  Each path is checked as a target before
  generation: a directory is refused, and it is a duplicate when
  another entry names it. `backend` on a TOML manifest is the default kind
  for entries that omit one. `muro.exs` still defaults a missing
  kind to `:elixir`.

  `muro_deps:` is optional. It is a keyword list of package names to
  git or Hex specs. `mix muro.deps.get` fetches those packages.
  `load/1` validates it with the other keys. `load_deps/1` validates
  only that key, so a project that imports packages and does not
  generate modules can omit `muro:` and `modules:`.

  A git spec is `{:git, url}` or `{:git, url, opts}`. `{:git, url}`
  is normalized to `{:git, url, []}`. `opts` may set `tag:`, `ref:`,
  or neither, and may set `root:`. Omitting both pins follows the
  remote's default branch. `tag:` and `ref:` together is an error.
  Any other key is an error, and the message names it.
  """

  defstruct [:version, :fuel, :modules, :deps, :source, backend: nil, refused: []]

  @keys [:backend, :fuel, :modules, :muro, :muro_deps, :refused]
  @refused_keys [:against, :book, :breaks]
  @entry_opts [:kind, :impl, :imports, :c_prefix, :runtime, :checker, :namespace, :validate]
  @dep_name ~r/\A[a-z][a-z0-9_]*\z/
  @hex_name ~r/\A[a-z][a-z0-9_-]*\z/
  @git_opts [:ref, :root, :tag]

  @doc """
  Directory the tasks treat as the project root.

  Inside a Mix project, when the working directory is that project
  or a subdirectory, this is the directory of `mix.exs`. Otherwise
  it is the working directory, including an archive run with no
  Mix project.
  """
  def root do
    cwd = canonical(File.cwd!())

    case Mix.Project.get() do
      nil ->
        cwd

      _project ->
        project = canonical(project_dir())

        if cwd == project or inside?(cwd, project) do
          project
        else
          cwd
        end
    end
  end

  @doc """
  Load and validate the manifest at `root`.

  `{:ok, manifest}` or `{:error, message}`. The message names every
  problem found in the file.
  """
  def load(root) when is_binary(root) do
    case read_term(root) do
      {:error, _} = err ->
        err

      :none ->
        {:error,
         "no manifest: expected muro.exs, muro.toml, [package.metadata.muro] in Cargo.toml, or a :muro key in mix.exs"}

      {:ok, term, source} ->
        with {:ok, manifest} <- validate(term, root) do
          {:ok, %{manifest | source: source}}
        end
    end
  end

  @doc """
  Load `muro_deps:` from the manifest at `root`.

  Same location rules as `load/1`, including the error when `muro.exs`
  and a `:muro` key both exist. Other keys are ignored. `{:ok, []}`
  when there is no manifest or no `muro_deps:` key. The list is the
  normalized dependency maps, sorted by name.
  """
  def load_deps(root) when is_binary(root) do
    case read_term(root) do
      :none ->
        {:ok, []}

      {:error, _} = err ->
        err

      {:ok, term, _source} ->
        deps_only(term)
    end
  end

  @doc """
  Nearest ancestor of `path`, starting at its own directory, that
  contains `muro.exs`, `mix.exs`, `muro.toml`, or a `Cargo.toml`
  with `[package.metadata.muro]`. `nil` when none does.
  """
  def find_root(path) when is_binary(path) do
    path = canonical(path)
    start = if File.dir?(path), do: path, else: Path.dirname(path)
    climb(start)
  end

  @doc """
  `muro.exs`, `mix.exs`, `muro.toml`, or `Cargo.toml` when that file
  is the manifest at `root`. `nil` when none of them is present.
  """
  def manifest_name(root) when is_binary(root) do
    root = canonical(root)

    cond do
      File.regular?(Path.join(root, "muro.exs")) -> "muro.exs"
      File.regular?(Path.join(root, "mix.exs")) -> "mix.exs"
      File.regular?(Path.join(root, "muro.toml")) -> "muro.toml"
      cargo_metadata_root?(root) -> "Cargo.toml"
      true -> nil
    end
  end

  @doc false
  def canonical(path) do
    path
    |> Path.expand()
    |> Path.split()
    |> resolve_links([], 32)
    |> Enum.reverse()
    |> then(fn
      [] -> "/"
      parts -> Path.join(parts)
    end)
  end

  @doc """
  Validate a manifest term. `root` is the project root used to
  resolve book and target paths.
  """
  def validate(term, root) when is_binary(root) do
    root = canonical(root)

    if Keyword.keyword?(term) do
      errors = key_errors(term)
      {version, errors} = take_version(term, errors)
      {fuel, errors} = take_fuel(term, errors)
      {backend, errors} = take_backend(term, errors)
      {modules, errors} = take_modules(term, root, errors)
      {refused, errors} = take_refused(term, root, errors)
      {deps, errors} = take_deps(term, errors)

      if errors == [] do
        {:ok,
         %__MODULE__{
           version: version,
           fuel: fuel,
           backend: backend,
           modules: modules,
           refused: refused,
           deps: deps,
           source: nil
         }}
      else
        {:error, Enum.join(errors, "\n")}
      end
    else
      {:error, "manifest must be a keyword list, got: #{inspect(term)}"}
    end
  end

  @doc """
  `:ok` when `manifest_version` equals `running`. Otherwise an error
  that names both versions.
  """
  def version_pin(manifest_version, running)
      when is_binary(manifest_version) and is_binary(running) do
    if manifest_version == running do
      :ok
    else
      {:error, "muro version mismatch: manifest says #{manifest_version}, running #{running}"}
    end
  end

  @doc """
  The `:muro` value from the loaded Mix project when that project's
  directory is `root`, or `:none`.
  """
  def mix_config(root) when is_binary(root) do
    case Mix.Project.get() do
      nil ->
        :none

      _project ->
        if canonical(project_dir()) == canonical(root) do
          case Keyword.fetch(Mix.Project.config(), :muro) do
            {:ok, value} -> {:ok, value}
            :error -> :none
          end
        else
          :none
        end
    end
  end

  @doc "Absolute path of a manifest book."
  def book_path(root, %{book: book}), do: Path.expand(book, root)

  @doc "Absolute path of a manifest target."
  def target_path(root, %{target: target}), do: Path.expand(target, root)

  defp read_term(root) do
    root = canonical(root)

    case present_labels(root) do
      [] ->
        :none

      [label] ->
        load_one(label, root)

      labels ->
        {:error, both_message(labels)}
    end
  end

  defp present_labels(root) do
    []
    |> label_if(File.regular?(Path.join(root, "muro.exs")), "muro.exs")
    |> label_if(match?({:ok, _value}, mix_config(root)), "the :muro key in mix.exs")
    |> label_if(File.regular?(Path.join(root, "muro.toml")), "muro.toml")
    |> label_if(cargo_metadata_root?(root), "[package.metadata.muro] in Cargo.toml")
  end

  defp label_if(labels, true, label), do: labels ++ [label]
  defp label_if(labels, false, _label), do: labels

  defp both_message([left, right]) do
    "#{left} and #{right} both define a manifest"
  end

  defp both_message(labels) do
    Enum.join(labels, ", ") <> " all define a manifest"
  end

  defp load_one("muro.exs", root) do
    case eval_exs(Path.join(root, "muro.exs")) do
      {:ok, term} -> {:ok, term, :muro_exs}
      {:error, _} = err -> err
    end
  end

  defp load_one("the :muro key in mix.exs", root) do
    {:ok, value} = mix_config(root)
    {:ok, value, :mix}
  end

  defp load_one("muro.toml", root) do
    case File.read(Path.join(root, "muro.toml")) do
      {:ok, text} ->
        case Muro.Toml.parse_muro(text, "muro.toml") do
          {:ok, term} -> {:ok, term, :muro_toml}
          {:error, _} = err -> err
        end

      {:error, reason} ->
        {:error, "muro.toml could not be read: #{inspect(reason)}"}
    end
  end

  defp load_one("[package.metadata.muro] in Cargo.toml", root) do
    case File.read(Path.join(root, "Cargo.toml")) do
      {:ok, text} ->
        case Muro.Toml.parse_cargo_metadata(text, "Cargo.toml") do
          {:ok, term} -> {:ok, term, :cargo}
          :none -> {:error, "Cargo.toml has no [package.metadata.muro] table"}
          {:error, _} = err -> err
        end

      {:error, reason} ->
        {:error, "Cargo.toml could not be read: #{inspect(reason)}"}
    end
  end

  defp deps_only(term) do
    if Keyword.keyword?(term) do
      case Keyword.fetch(term, :muro_deps) do
        :error ->
          {:ok, []}

        {:ok, deps} ->
          {deps, errors} = validate_deps(deps, [])

          if errors == [] do
            {:ok, deps}
          else
            {:error, Enum.join(errors, "\n")}
          end
      end
    else
      {:error, "manifest must be a keyword list, got: #{inspect(term)}"}
    end
  end

  defp climb(dir) do
    cond do
      File.regular?(Path.join(dir, "muro.exs")) ->
        dir

      File.regular?(Path.join(dir, "mix.exs")) ->
        dir

      File.regular?(Path.join(dir, "muro.toml")) ->
        dir

      cargo_metadata_root?(dir) ->
        dir

      true ->
        parent = Path.dirname(dir)
        if parent == dir, do: nil, else: climb(parent)
    end
  end

  defp cargo_metadata_root?(dir) do
    path = Path.join(dir, "Cargo.toml")
    File.regular?(path) and Muro.Toml.cargo_metadata?(File.read!(path))
  end

  defp eval_exs(path) do
    try do
      {term, _binding} = Code.eval_file(path)
      {:ok, term}
    rescue
      error ->
        {:error, "muro.exs failed to evaluate: #{Exception.message(error)}"}
    end
  end

  defp key_errors(term) do
    unknown = term |> Keyword.keys() |> Enum.uniq() |> Enum.reject(&(&1 in @keys)) |> Enum.sort()

    repeated =
      term
      |> Keyword.keys()
      |> Enum.frequencies()
      |> Enum.filter(fn {_key, count} -> count > 1 end)
      |> Enum.map(fn {key, _count} -> key end)
      |> Enum.sort()

    unknown_error(unknown) ++ repeated_error(repeated)
  end

  defp unknown_error([]), do: []

  defp unknown_error(keys) do
    ["manifest has unknown keys: #{inspect(keys)}"]
  end

  defp repeated_error([]), do: []

  defp repeated_error(keys) do
    ["manifest repeats #{Enum.map_join(keys, ", ", &inspect/1)}"]
  end

  defp take_version(term, errors) do
    case Keyword.fetch(term, :muro) do
      :error ->
        {nil, errors ++ ["manifest is missing muro:"]}

      {:ok, version} ->
        if version_string?(version) do
          {version, errors}
        else
          {nil, errors ++ ["manifest muro: must be a version string, got: #{inspect(version)}"]}
        end
    end
  end

  defp version_string?(version) when is_binary(version) do
    version != "" and not String.contains?(version, "\n") and not String.contains?(version, "\r")
  end

  defp version_string?(_version), do: false

  defp take_deps(term, errors) do
    case Keyword.fetch(term, :muro_deps) do
      :error -> {[], errors}
      {:ok, deps} -> validate_deps(deps, errors)
    end
  end

  defp validate_deps(deps, errors) when is_list(deps) do
    if Keyword.keyword?(deps) do
      errors = errors ++ duplicate_dep_errors(deps)

      {entries, errors} =
        Enum.reduce(deps, {[], errors}, fn {name, spec}, {entries, errors} ->
          case validate_dep(name, spec) do
            {:ok, dep} -> {entries ++ [dep], errors}
            {:error, msg} -> {entries, errors ++ [msg]}
          end
        end)

      {Enum.sort_by(entries, & &1.name), errors}
    else
      {[], errors ++ ["muro_deps must be a keyword list, got: #{inspect(deps)}"]}
    end
  end

  defp validate_deps(deps, errors) do
    {[], errors ++ ["muro_deps must be a keyword list, got: #{inspect(deps)}"]}
  end

  defp duplicate_dep_errors(deps) do
    deps
    |> Keyword.keys()
    |> Enum.frequencies()
    |> Enum.filter(fn {_name, count} -> count > 1 end)
    |> Enum.map(fn {name, _count} -> name end)
    |> Enum.sort()
    |> Enum.map(fn name -> "muro_deps entry #{dep_label(name)}: duplicate name" end)
  end

  defp validate_dep(name, spec) do
    with :ok <- validate_dep_name(name),
         {:ok, dep} <- validate_spec(name, spec) do
      {:ok, Map.put(dep, :name, Atom.to_string(name))}
    end
  end

  defp validate_dep_name(name) when is_atom(name) do
    text = Atom.to_string(name)

    if Regex.match?(@dep_name, text) do
      :ok
    else
      {:error, "muro_deps entry #{text}: name must match [a-z][a-z0-9_]*"}
    end
  end

  defp validate_dep_name(name) do
    {:error, "muro_deps entry #{inspect(name)}: name must be an atom matching [a-z][a-z0-9_]*"}
  end

  defp validate_spec(name, {:git, url}) do
    validate_spec(name, {:git, url, []})
  end

  defp validate_spec(name, {:git, url, opts}) do
    label = dep_label(name)

    with :ok <- validate_url(label, url),
         {:ok, pin, root} <- validate_git_opts(label, opts) do
      {:ok, git_dep(url, pin, root)}
    end
  end

  defp validate_spec(name, {:hex, package, requirement}) do
    label = dep_label(name)

    with :ok <- validate_hex_package(label, package),
         :ok <- validate_requirement(label, requirement) do
      {:ok,
       %{
         kind: :hex,
         package: package,
         requirement: requirement,
         root: "priv/muro",
         source: {:hex, package, requirement}
       }}
    end
  end

  defp validate_spec(name, other) do
    {:error, "muro_deps entry #{dep_label(name)}: unknown source #{inspect(other)}"}
  end

  defp git_dep(url, :head, root) do
    %{
      kind: :git,
      url: url,
      pin: :head,
      root: root,
      source: {:git, url, git_source_opts(:head, root)}
    }
  end

  defp git_dep(url, {:tag, tag}, root) do
    %{
      kind: :git,
      url: url,
      pin: {:tag, tag},
      root: root,
      source: {:git, url, git_source_opts(tag: tag, root: root)}
    }
  end

  defp git_dep(url, {:ref, ref}, root) do
    %{
      kind: :git,
      url: url,
      pin: {:ref, ref},
      root: root,
      source: {:git, url, git_source_opts(ref: ref, root: root)}
    }
  end

  defp git_source_opts(:head, "."), do: []
  defp git_source_opts(:head, root), do: [root: root]
  defp git_source_opts(tag: tag, root: "."), do: [tag: tag]
  defp git_source_opts(tag: tag, root: root), do: [tag: tag, root: root]
  defp git_source_opts(ref: ref, root: "."), do: [ref: ref]
  defp git_source_opts(ref: ref, root: root), do: [ref: ref, root: root]

  defp validate_git_opts(label, opts) when is_list(opts) do
    if Keyword.keyword?(opts) do
      unknown =
        opts |> Keyword.keys() |> Enum.uniq() |> Enum.reject(&(&1 in @git_opts)) |> Enum.sort()

      repeated =
        opts
        |> Keyword.keys()
        |> Enum.frequencies()
        |> Enum.filter(fn {_key, count} -> count > 1 end)
        |> Enum.map(fn {key, _count} -> key end)
        |> Enum.sort()

      cond do
        unknown != [] ->
          {:error, "muro_deps entry #{label}: unknown option #{inspect(unknown)}"}

        repeated != [] ->
          {:error,
           "muro_deps entry #{label}: repeats #{Enum.map_join(repeated, ", ", &inspect/1)}"}

        Keyword.has_key?(opts, :tag) and Keyword.has_key?(opts, :ref) ->
          {:error, "muro_deps entry #{label}: tag and ref are both set"}

        Keyword.has_key?(opts, :tag) ->
          with :ok <- validate_token(label, "tag", opts[:tag]),
               {:ok, root} <- take_root(label, opts) do
            {:ok, {:tag, opts[:tag]}, root}
          end

        Keyword.has_key?(opts, :ref) ->
          with :ok <- validate_token(label, "ref", opts[:ref]),
               {:ok, root} <- take_root(label, opts) do
            {:ok, {:ref, opts[:ref]}, root}
          end

        true ->
          with {:ok, root} <- take_root(label, opts) do
            {:ok, :head, root}
          end
      end
    else
      {:error, "muro_deps entry #{label}: options must be a keyword list, got: #{inspect(opts)}"}
    end
  end

  defp validate_git_opts(label, opts) do
    {:error, "muro_deps entry #{label}: options must be a keyword list, got: #{inspect(opts)}"}
  end

  defp validate_url(label, url) do
    cond do
      not is_binary(url) ->
        {:error, "muro_deps entry #{label}: url must be a string, got: #{inspect(url)}"}

      url == "" or String.contains?(url, "\n") or String.contains?(url, "\r") ->
        {:error, "muro_deps entry #{label}: url must be a non-empty string without newlines"}

      String.starts_with?(url, "-") ->
        {:error, "muro_deps entry #{label}: url must not start with -"}

      true ->
        :ok
    end
  end

  defp validate_token(label, field, value) do
    if plain_token?(value) do
      :ok
    else
      {:error,
       "muro_deps entry #{label}: #{field} must be a non-empty string that does not start with -, got: #{inspect(value)}"}
    end
  end

  defp take_root(label, opts) do
    case Keyword.fetch(opts, :root) do
      :error ->
        {:ok, "."}

      {:ok, root} ->
        cond do
          not plain_token?(root) ->
            {:error,
             "muro_deps entry #{label}: root must be a relative directory, got: #{inspect(root)}"}

          Path.type(root) != :relative ->
            {:error,
             "muro_deps entry #{label}: root must be a relative directory, got: #{inspect(root)}"}

          bad_root?(root) ->
            {:error,
             "muro_deps entry #{label}: root must not contain .. or an empty segment, got: #{inspect(root)}"}

          true ->
            {:ok, root}
        end
    end
  end

  defp plain_token?(value) when is_binary(value) do
    value != "" and not String.contains?(value, "\n") and not String.contains?(value, "\r") and
      not String.starts_with?(value, "-")
  end

  defp plain_token?(_value), do: false

  defp bad_root?("."), do: false

  defp bad_root?(root) do
    String.contains?(root, "\\") or
      Enum.any?(String.split(root, "/"), fn seg -> seg in ["", ".", ".."] end)
  end

  defp validate_hex_package(label, package) do
    if is_binary(package) and Regex.match?(@hex_name, package) do
      :ok
    else
      {:error,
       "muro_deps entry #{label}: package name must match [a-z][a-z0-9_-]*, got: #{inspect(package)}"}
    end
  end

  defp validate_requirement(label, requirement) do
    cond do
      not is_binary(requirement) or String.contains?(requirement, "\n") or
          String.contains?(requirement, "\r") ->
        {:error, "muro_deps entry #{label}: bad requirement #{inspect(requirement)}"}

      true ->
        case Version.parse_requirement(requirement) do
          {:ok, _req} -> :ok
          :error -> {:error, "muro_deps entry #{label}: bad requirement #{inspect(requirement)}"}
        end
    end
  end

  defp dep_label(name) when is_atom(name), do: Atom.to_string(name)
  defp dep_label(name), do: inspect(name)

  defp take_backend(term, errors) do
    case Keyword.fetch(term, :backend) do
      :error ->
        {nil, errors}

      {:ok, backend}
      when backend in [
             :elixir,
             :core,
             :c,
             :rust,
             :rust_runtime,
             :rattle,
             :rattle_runtime,
             :zig,
             :asm,
             :otp,
             :js,
             :python,
             :go,
             :v,
             :cobol,
             :mbi,
             :exunit,
             :pytest,
             :rust_test,
             :csharp_test,
             :fsharp_test,
             :family_json,
             :mermaid
           ] ->
        {backend, errors}

      {:ok, backend} ->
        {nil,
         errors ++
           [
             "manifest backend: must be elixir, core, c, rust, rust-runtime, rattle, rattle-runtime, zig, asm, otp, js, python, go, v, cobol, mbi, exunit, pytest, rust-test, csharp-test, fsharp-test, family-json, or mermaid, got: #{inspect(backend)}"
           ]}
    end
  end

  defp take_fuel(term, errors) do
    case Keyword.fetch(term, :fuel) do
      :error ->
        {Muro.Check.default_fuel(), errors}

      {:ok, fuel} when is_integer(fuel) and fuel > 0 ->
        {fuel, errors}

      {:ok, fuel} ->
        {nil, errors ++ ["manifest fuel: must be a positive integer, got: #{inspect(fuel)}"]}
    end
  end

  defp take_refused(term, root, errors) do
    case Keyword.fetch(term, :refused) do
      :error ->
        {[], errors}

      {:ok, entries} when is_list(entries) ->
        validate_refused(entries, root, errors)

      {:ok, other} ->
        {[], errors ++ ["manifest refused: must be a list, got: #{inspect(other)}"]}
    end
  end

  defp validate_refused(entries, root, errors) do
    {kept, errors} =
      entries
      |> Enum.with_index(1)
      |> Enum.reduce({[], errors}, fn {entry, index}, {kept, errors} ->
        {entry, entry_errors} = validate_refused_entry(entry, index, root)
        kept = if entry == nil, do: kept, else: kept ++ [entry]
        {kept, errors ++ entry_errors}
      end)

    {kept, errors}
  end

  defp validate_refused_entry(entry, index, root) do
    if Keyword.keyword?(entry) do
      finish_refused(entry, index, root)
    else
      {nil, ["refused entry #{index} is not a keyword list, got: #{inspect(entry)}"]}
    end
  end

  defp finish_refused(entry, index, root) do
    unknown =
      entry
      |> Keyword.keys()
      |> Enum.uniq()
      |> Enum.reject(&(&1 in @refused_keys))
      |> Enum.sort()

    repeated =
      entry
      |> Keyword.keys()
      |> Enum.frequencies()
      |> Enum.filter(fn {_key, count} -> count > 1 end)
      |> Enum.map(fn {key, _count} -> key end)
      |> Enum.sort()

    key_errors =
      Enum.map(unknown, &"refused entry #{index}: unknown key #{&1}") ++
        Enum.map(repeated, &"refused entry #{index}: repeats #{&1}")

    {book, book_errors} = refused_book(entry, index, root)
    {breaks, breaks_errors} = refused_breaks(entry, index)
    {against, against_errors} = refused_against(entry, index, root)

    errors = key_errors ++ book_errors ++ breaks_errors ++ against_errors

    entry =
      if book && breaks && errors == [] do
        %{book: book, breaks: breaks, against: against}
      end

    {entry, errors}
  end

  defp refused_book(entry, index, root) do
    case Keyword.fetch(entry, :book) do
      :error ->
        {nil, ["refused entry #{index}: missing book"]}

      {:ok, book} ->
        refused_path(book, index, root, "book")
    end
  end

  defp refused_against(entry, index, root) do
    case Keyword.fetch(entry, :against) do
      :error ->
        {nil, []}

      {:ok, against} ->
        refused_path(against, index, root, "against")
    end
  end

  defp refused_path(path, index, root, noun) do
    case normalize_inside(root, path) do
      {:ok, rel} ->
        if File.regular?(Path.expand(rel, root)) do
          {rel, []}
        else
          {nil, ["refused entry #{index}: missing #{noun} #{rel}"]}
        end

      {:error, :outside} ->
        {nil, ["refused entry #{index}: #{noun} is outside the project: #{inspect(path)}"]}

      :bad ->
        {nil,
         [
           "refused entry #{index}: #{noun} must be a relative path inside the project, got: #{inspect(path)}"
         ]}
    end
  end

  defp refused_breaks(entry, index) do
    case Keyword.fetch(entry, :breaks) do
      :error ->
        {nil, ["refused entry #{index}: missing breaks"]}

      {:ok, name} when is_binary(name) ->
        normalize_breaks([name], index)

      {:ok, names} when is_list(names) ->
        normalize_breaks(names, index)

      {:ok, other} ->
        {nil,
         [
           "refused entry #{index}: breaks must be a string or a list of strings, got: #{inspect(other)}"
         ]}
    end
  end

  defp normalize_breaks([], index), do: {nil, ["refused entry #{index}: breaks is empty"]}

  defp normalize_breaks(names, index) do
    cond do
      Enum.any?(names, &(not is_binary(&1))) ->
        {nil,
         [
           "refused entry #{index}: breaks must be a string or a list of strings, got: #{inspect(names)}"
         ]}

      Enum.any?(names, &(&1 == "")) ->
        {nil, ["refused entry #{index}: breaks must name a requirement"]}

      name = repeated_break(names) ->
        {nil, ["refused entry #{index}: breaks repeats #{name}"]}

      true ->
        {names, []}
    end
  end

  defp repeated_break(names) do
    names
    |> Enum.frequencies()
    |> Enum.find_value(fn {name, count} -> if count > 1, do: name end)
  end

  defp take_modules(term, root, errors) do
    case Keyword.fetch(term, :modules) do
      :error ->
        {[], errors ++ ["manifest is missing modules:"]}

      {:ok, modules} when is_list(modules) ->
        validate_modules(modules, root, errors)

      {:ok, modules} ->
        {[], errors ++ ["manifest modules: must be a list, got: #{inspect(modules)}"]}
    end
  end

  defp validate_modules(modules, root, errors) do
    {indexed, errors, _seen} =
      modules
      |> Enum.with_index(1)
      |> Enum.reduce({[], errors, %{}}, fn {entry, index}, {indexed, errors, seen} ->
        {entry, entry_errors, seen} = validate_entry(entry, index, root, seen)
        {seen, header_errors} = reserve_header(entry, index, root, seen)
        indexed = if entry == nil, do: indexed, else: indexed ++ [{index, entry}]
        {indexed, errors ++ entry_errors ++ header_errors, seen}
      end)

    entries = Enum.map(indexed, fn {_index, entry} -> entry end)
    {entries, errors ++ pytest_env_errors(indexed)}
  end

  # `MURO_IMPL_<STEM>` folds `-` and `_` together and uppercases the
  # basename. Two pytest entries that share that variable cannot name
  # two implementations when the tests run.
  defp pytest_env_errors(indexed) do
    indexed
    |> Enum.filter(fn {_index, entry} -> entry.kind == :pytest end)
    |> Enum.group_by(fn {_index, entry} -> Muro.Emit.Pytest.impl_env(entry.book) end)
    |> Enum.flat_map(fn {env, group} ->
      case group do
        [_one] ->
          []

        many ->
          listed =
            Enum.map_join(many, ", ", fn {index, entry} ->
              "#{index} (#{entry.book})"
            end)

          ["#{env} is shared by pytest modules entries #{listed}"]
      end
    end)
  end

  defp validate_entry({book, target, opts}, index, root, seen)
       when is_binary(target) and is_list(opts) do
    if Keyword.keyword?(opts) do
      finish_entry(book, nil, target, opts, index, root, seen)
    else
      bad_entry({book, target, opts}, index, seen)
    end
  end

  defp validate_entry({book, module, target}, index, root, seen) do
    finish_entry(book, module, target, [], index, root, seen)
  end

  defp validate_entry({book, module, target, opts}, index, root, seen) do
    if Keyword.keyword?(opts) do
      finish_entry(book, module, target, opts, index, root, seen)
    else
      bad_entry({book, module, target, opts}, index, seen)
    end
  end

  defp validate_entry(other, index, _root, seen) do
    bad_entry(other, index, seen)
  end

  defp bad_entry(other, index, seen) do
    {nil, ["modules entry #{index} is not {book, module, target}: #{inspect(other)}"], seen}
  end

  defp finish_entry(book, module, target, opts, index, root, seen) do
    {book_rel, book_errors} = validate_book(book, index, root)
    {target_rel, target_errors, seen} = validate_target(target, index, root, seen)
    opt_errors = option_errors(opts, index)
    {kind, kind_errors} = take_kind(opts, index)
    module_errors = validate_module(module, index, kind)
    {impl, impl_errors} = take_impl(opts, kind, kind_errors == [], index)
    {imports, import_errors} = take_imports(opts, kind, kind_errors == [], index)
    {c_prefix, c_prefix_errors} = take_c_prefix(opts, kind, kind_errors == [], index)
    {runtime, runtime_errors} = take_runtime(opts, kind, kind_errors == [], index)

    {checker, checker_errors} =
      take_checker(opts, kind, kind_errors == [], target_rel, index, root)

    {namespace, namespace_errors} = take_namespace(opts, kind, kind_errors == [], index)
    {validate, validate_errors} = take_validate(opts, kind, kind_errors == [], index)

    ext_errors =
      if is_binary(target_rel) and kind_errors == [] do
        extension_errors(kind, target_rel, index)
      else
        []
      end

    errors =
      book_errors ++
        module_errors ++
        target_errors ++
        opt_errors ++
        kind_errors ++
        impl_errors ++
        import_errors ++
        c_prefix_errors ++
        runtime_errors ++ checker_errors ++ namespace_errors ++ validate_errors ++ ext_errors

    entry =
      if book_rel && target_rel && errors == [] do
        base_entry = %{
          book: book_rel,
          module: module,
          target: target_rel,
          kind: kind,
          impl: impl,
          imports: imports,
          c_prefix: c_prefix,
          runtime: runtime,
          checker: checker,
          namespace: namespace
        }

        if validate, do: Map.put(base_entry, :validate, true), else: base_entry
      end

    {entry, errors, seen}
  end

  defp option_errors(opts, index) do
    unknown =
      opts
      |> Keyword.keys()
      |> Enum.uniq()
      |> Enum.reject(&(&1 in @entry_opts))
      |> Enum.sort()

    repeated =
      opts
      |> Keyword.keys()
      |> Enum.frequencies()
      |> Enum.filter(fn {_key, count} -> count > 1 end)
      |> Enum.map(fn {key, _count} -> key end)
      |> Enum.sort()

    unknown_opts(unknown, index) ++ repeated_opts(repeated, index)
  end

  defp unknown_opts([], _index), do: []

  defp unknown_opts(keys, index) do
    ["modules entry #{index}: unknown options #{inspect(keys)}"]
  end

  defp repeated_opts([], _index), do: []

  defp repeated_opts(keys, index) do
    ["modules entry #{index}: repeated options #{inspect(keys)}"]
  end

  defp take_kind(opts, index) do
    case Keyword.fetch(opts, :kind) do
      :error ->
        {:elixir, []}

      {:ok, kind}
      when kind in [
             :elixir,
             :core,
             :exunit,
             :pytest,
             :rust_test,
             :csharp_test,
             :fsharp_test,
             :otp,
             :c,
             :rust,
             :rust_runtime,
             :rattle,
             :rattle_runtime,
             :zig,
             :asm,
             :js,
             :python,
             :go,
             :v,
             :cobol,
             :mbi,
             :family_json,
             :mermaid
           ] ->
        {kind, []}

      {:ok, kind} ->
        {:elixir, ["modules entry #{index}: unknown kind #{inspect(kind)}"]}
    end
  end

  defp take_impl(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :impl) do
      :error ->
        {nil, []}

      {:ok, impl} ->
        errors =
          []
          |> impl_kind_error(kind, kind_ok?, index)
          |> impl_alias_error(impl, kind, index)

        if errors == [], do: {impl, []}, else: {nil, errors}
    end
  end

  defp impl_kind_error(errors, kind, true, _index)
       when kind in [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test],
       do: errors

  defp impl_kind_error(errors, _kind, true, index) do
    errors ++
      [
        "modules entry #{index}: impl: is only valid for kind: :exunit, kind: :pytest, kind: :rust_test, kind: :csharp_test, or kind: :fsharp_test"
      ]
  end

  defp impl_kind_error(errors, _kind, false, _index), do: errors

  defp take_imports(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :imports) do
      :error ->
        {false, []}

      {:ok, value} ->
        errors =
          []
          |> import_kind_error(kind, kind_ok?, index)
          |> import_bool_error(value, index)

        if errors == [], do: {value, []}, else: {false, errors}
    end
  end

  defp import_kind_error(errors, kind, true, _index)
       when kind in [:exunit, :pytest, :rust_test, :csharp_test, :fsharp_test],
       do: errors

  defp import_kind_error(errors, _kind, true, index) do
    errors ++
      [
        "modules entry #{index}: imports: is only valid for kind: :exunit, kind: :pytest, kind: :rust_test, kind: :csharp_test, or kind: :fsharp_test"
      ]
  end

  defp import_kind_error(errors, _kind, false, _index), do: errors

  defp import_bool_error(errors, value, _index) when is_boolean(value), do: errors

  defp import_bool_error(errors, value, index) do
    errors ++ ["modules entry #{index}: imports: must be a boolean, got: #{inspect(value)}"]
  end

  # Omitted means the C names stay the source spellings. The string is
  # concatenated, so it includes the separator (`admit_`).
  defp take_c_prefix(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :c_prefix) do
      :error ->
        {nil, []}

      {:ok, value} ->
        errors =
          []
          |> c_prefix_kind_error(kind, kind_ok?, index)
          |> c_prefix_text_error(value, index)

        if errors == [], do: {value, []}, else: {nil, errors}
    end
  end

  # The shared runtime module a `:rust` book is `use`d from. The path is
  # the Rust path of a module the `:rust_runtime` entry writes.
  defp take_runtime(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :runtime) do
      :error ->
        {nil, []}

      {:ok, value} ->
        errors =
          cond do
            kind_ok? and kind not in [:rust, :rattle] ->
              ["modules entry #{index}: runtime: is only valid for kind: :rust or kind: :rattle"]

            kind == :rattle and not (is_binary(value) and Muro.Emit.Rattle.runtime_path?(value)) ->
              [
                "modules entry #{index}: runtime: must be a Rattle path such as crate::muro_rt, got: #{inspect(value)}"
              ]

            kind != :rattle and not (is_binary(value) and Muro.Emit.Rust.runtime_path?(value)) ->
              [
                "modules entry #{index}: runtime: must be a Rust path such as crate::muro_rt, got: #{inspect(value)}"
              ]

            true ->
              []
          end

        if errors == [], do: {value, []}, else: {nil, errors}
    end
  end

  # The order checker as its own module. Omitted, the checker stays
  # in the pytest file. The path is reserved as a target afterwards.
  defp take_checker(opts, kind, kind_ok?, target_rel, index, root) do
    case Keyword.fetch(opts, :checker) do
      :error ->
        {nil, []}

      {:ok, value} ->
        cond do
          kind_ok? and kind != :pytest ->
            {nil, ["modules entry #{index}: checker: is only valid for kind: :pytest"]}

          not (is_binary(value) and String.ends_with?(value, ".py")) ->
            {nil,
             [
               "modules entry #{index}: checker must be a path ending in .py, got: #{inspect(value)}"
             ]}

          true ->
            case normalize_inside(root, value) do
              {:ok, rel} ->
                cond do
                  is_binary(target_rel) and rel == target_rel ->
                    {nil, ["modules entry #{index}: checker equals target #{rel}"]}

                  File.dir?(Path.expand(rel, root)) ->
                    {nil, ["modules entry #{index}: checker is a directory: #{rel}"]}

                  true ->
                    case Muro.Emit.Pytest.checker_module(rel) do
                      {:ok, _mod} ->
                        {rel, []}

                      {:error, detail} ->
                        {nil,
                         [
                           "modules entry #{index}: checker #{rel} is not a Python module (#{detail})"
                         ]}
                    end
                end

              {:error, :outside} ->
                {nil,
                 ["modules entry #{index}: checker is outside the project: #{inspect(value)}"]}

              :bad ->
                {nil,
                 [
                   "modules entry #{index}: checker must be a relative path inside the project ending in .py, got: #{inspect(value)}"
                 ]}
            end
        end
    end
  end

  defp c_prefix_kind_error(errors, :c, true, _index), do: errors

  defp c_prefix_kind_error(errors, _kind, true, index) do
    errors ++ ["modules entry #{index}: c_prefix: is only valid for kind: :c"]
  end

  defp c_prefix_kind_error(errors, _kind, false, _index), do: errors

  defp c_prefix_text_error(errors, value, index)
       when is_binary(value) and value != "" do
    if value =~ ~r/\A[A-Za-z_][A-Za-z0-9_]*\z/ do
      errors
    else
      errors ++
        [
          "modules entry #{index}: c_prefix: must be a C identifier prefix, got: #{inspect(value)}"
        ]
    end
  end

  defp c_prefix_text_error(errors, value, index) do
    errors ++
      ["modules entry #{index}: c_prefix: must be a C identifier prefix, got: #{inspect(value)}"]
  end

  defp impl_alias_error(errors, impl, :pytest, index) do
    if Muro.Emit.Pytest.module_name?(impl) do
      errors
    else
      errors ++
        ["modules entry #{index}: impl must be a Python module name, got: #{inspect(impl)}"]
    end
  end

  defp impl_alias_error(errors, impl, :rust_test, index) do
    if Muro.Emit.RustTest.module_path?(impl) do
      errors
    else
      errors ++
        ["modules entry #{index}: impl must be a Rust path, got: #{inspect(impl)}"]
    end
  end

  defp impl_alias_error(errors, impl, :csharp_test, index) do
    if Muro.Emit.CSharpTest.type_name?(impl) do
      errors
    else
      errors ++
        ["modules entry #{index}: impl must be a C# type name, got: #{inspect(impl)}"]
    end
  end

  defp impl_alias_error(errors, impl, :fsharp_test, index) do
    if Muro.Emit.FSharpTest.module_name?(impl) do
      errors
    else
      errors ++
        ["modules entry #{index}: impl must be an F# module name, got: #{inspect(impl)}"]
    end
  end

  defp impl_alias_error(errors, impl, _kind, index) do
    if alias_atom?(impl) do
      errors
    else
      errors ++ ["modules entry #{index}: impl is not an alias atom, got: #{inspect(impl)}"]
    end
  end

  defp validate_book(book, index, root) do
    case normalize_inside(root, book) do
      {:ok, rel} ->
        if File.regular?(Path.expand(rel, root)) do
          {rel, []}
        else
          {nil, ["modules entry #{index}: missing book #{rel}"]}
        end

      {:error, :outside} ->
        {nil, ["modules entry #{index}: book is outside the project: #{inspect(book)}"]}

      :bad ->
        {nil,
         [
           "modules entry #{index}: book must be a relative path inside the project, got: #{inspect(book)}"
         ]}
    end
  end

  defp validate_target(target, index, root, seen) do
    case normalize_inside(root, target) do
      {:ok, rel} ->
        abs = Path.expand(rel, root)

        cond do
          File.dir?(abs) ->
            {nil, ["modules entry #{index}: target is a directory: #{rel}"], seen}

          Map.has_key?(seen, rel) ->
            {nil, ["duplicate target #{rel} (modules entries #{seen[rel]} and #{index})"], seen}

          true ->
            {rel, [], Map.put(seen, rel, index)}
        end

      {:error, :outside} ->
        {nil, ["modules entry #{index}: target is outside the project: #{inspect(target)}"], seen}

      :bad ->
        {nil,
         [
           "modules entry #{index}: target must be a relative path inside the project, got: #{inspect(target)}"
         ], seen}
    end
  end

  defp take_namespace(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :namespace) do
      :error ->
        {nil, []}

      {:ok, value} ->
        errors =
          []
          |> namespace_kind_error(kind, kind_ok?, index)
          |> namespace_value_error(value, kind, kind_ok?, index)

        if errors == [], do: {value, []}, else: {nil, errors}
    end
  end

  defp namespace_kind_error(errors, kind, true, _index)
       when kind in [:csharp_test, :fsharp_test],
       do: errors

  defp namespace_kind_error(errors, _kind, true, index) do
    errors ++
      [
        "modules entry #{index}: namespace: is only valid for kind: :csharp_test or kind: :fsharp_test"
      ]
  end

  defp namespace_kind_error(errors, _kind, false, _index), do: errors

  defp namespace_value_error(errors, value, :csharp_test, true, index) do
    if Muro.Emit.CSharpTest.namespace_name?(value) do
      errors
    else
      errors ++
        [
          "modules entry #{index}: namespace must be a C# namespace name, got: #{inspect(value)}"
        ]
    end
  end

  defp namespace_value_error(errors, value, :fsharp_test, true, index) do
    if Muro.Emit.FSharpTest.namespace_name?(value) do
      errors
    else
      errors ++
        [
          "modules entry #{index}: namespace must be an F# namespace name, got: #{inspect(value)}"
        ]
    end
  end

  defp namespace_value_error(errors, _value, _kind, _kind_ok?, _index), do: errors

  defp take_validate(opts, kind, kind_ok?, index) do
    case Keyword.fetch(opts, :validate) do
      :error ->
        {false, []}

      {:ok, value} ->
        errors =
          cond do
            kind_ok? and kind != :core ->
              ["modules entry #{index}: validate: is only valid for kind: :core"]

            not is_boolean(value) ->
              ["modules entry #{index}: validate: must be a boolean, got: #{inspect(value)}"]

            true ->
              []
          end

        if errors == [], do: {value, []}, else: {false, errors}
    end
  end

  defp validate_module(nil, _index, kind)
       when kind in [
              :core,
              :c,
              :rust,
              :rust_runtime,
              :rattle,
              :rattle_runtime,
              :zig,
              :asm,
              :js,
              :python,
              :go,
              :v,
              :cobol,
              :otp,
              :mbi,
              :pytest,
              :rust_test,
              :csharp_test,
              :fsharp_test,
              :family_json,
              :mermaid
            ],
       do: []

  defp validate_module(module, index, kind)
       when not is_nil(module) and kind in [:csharp_test, :fsharp_test] do
    [
      "modules entry #{index}: module is not valid for kind: #{inspect(kind)}; use namespace: instead"
    ]
  end

  defp validate_module(module, index, :core) when not is_nil(module) do
    case Muro.Emit.Core.check_module_name(module) do
      :ok ->
        []

      {:error, reason} ->
        ["modules entry #{index}: #{reason}"]
    end
  end

  defp validate_module(module, index, _kind) do
    if alias_atom?(module) do
      []
    else
      ["modules entry #{index}: module is not an alias atom, got: #{inspect(module)}"]
    end
  end

  defp extension_errors(:core, rel, index), do: extension_errors(rel, ".core", :core, index)
  defp extension_errors(:c, rel, index), do: extension_errors(rel, ".c", :c, index)
  defp extension_errors(:rust, rel, index), do: extension_errors(rel, ".rs", :rust, index)

  defp extension_errors(:rust_runtime, rel, index),
    do: extension_errors(rel, ".rs", :rust_runtime, index)

  defp extension_errors(:rattle, rel, index), do: extension_errors(rel, ".rt", :rattle, index)

  defp extension_errors(:rattle_runtime, rel, index),
    do: extension_errors(rel, ".rt", :rattle_runtime, index)

  defp extension_errors(:zig, rel, index), do: extension_errors(rel, ".zig", :zig, index)
  defp extension_errors(:asm, rel, index), do: extension_errors(rel, ".s", :asm, index)
  defp extension_errors(:js, rel, index), do: extension_errors(rel, ".mjs", :js, index)
  defp extension_errors(:python, rel, index), do: extension_errors(rel, ".py", :python, index)
  defp extension_errors(:go, rel, index), do: extension_errors(rel, ".go", :go, index)
  defp extension_errors(:v, rel, index), do: extension_errors(rel, ".v", :v, index)
  defp extension_errors(:cobol, rel, index), do: extension_errors(rel, ".cob", :cobol, index)
  defp extension_errors(:pytest, rel, index), do: extension_errors(rel, ".py", :pytest, index)

  defp extension_errors(:rust_test, rel, index),
    do: extension_errors(rel, ".rs", :rust_test, index)

  defp extension_errors(:csharp_test, rel, index),
    do: extension_errors(rel, ".cs", :csharp_test, index)

  defp extension_errors(:fsharp_test, rel, index),
    do: extension_errors(rel, ".fs", :fsharp_test, index)

  defp extension_errors(:otp, rel, index), do: extension_errors(rel, ".ex", :otp, index)
  defp extension_errors(:mbi, rel, index), do: extension_errors(rel, ".mbi", :mbi, index)

  defp extension_errors(:family_json, rel, index),
    do: extension_errors(rel, ".json", :family_json, index)

  defp extension_errors(:mermaid, rel, index), do: extension_errors(rel, ".mmd", :mermaid, index)

  defp extension_errors(_kind, _rel, _index), do: []

  defp extension_errors(rel, suffix, kind, index) do
    if String.ends_with?(rel, suffix) do
      []
    else
      [
        "modules entry #{index}: target for kind #{inspect(kind)} must end with #{suffix}, got: #{inspect(rel)}"
      ]
    end
  end

  defp reserve_header(nil, _index, _root, seen), do: {seen, []}

  # The `.h` beside a `:c` target is an output. Duplicate detection
  # alone accepts a path that is already a directory, and generation
  # then writes the `.c` before `File.write!` fails on the header.
  defp reserve_header(%{kind: :c, target: rel}, index, root, seen) do
    header = Path.rootname(rel) <> ".h"
    {_header, errors, seen} = validate_target(header, index, root, seen)
    {seen, errors}
  end

  # The `.d.ts` and the `.d.mts` beside a `:js` target are outputs,
  # reserved the same way. `.d.mts` is the file TypeScript attaches to
  # an import of the `.mjs`. `.d.ts` is the file an extensionless import reads.
  defp reserve_header(%{kind: :js, target: rel}, index, root, seen) do
    rootname = Path.rootname(rel)

    Enum.reduce([rootname <> ".d.ts", rootname <> ".d.mts"], {seen, []}, fn header,
                                                                            {seen, errors} ->
      {_header, more, seen} = validate_target(header, index, root, seen)
      {seen, errors ++ more}
    end)
  end

  # The `.pyi` beside a `:python` target is an output, reserved the
  # same way. `Muro.Emit.Python.render/3` returns that stub whenever
  # it returns the module.
  defp reserve_header(%{kind: :python, target: rel}, index, root, seen) do
    header = Path.rootname(rel) <> ".pyi"
    {_header, errors, seen} = validate_target(header, index, root, seen)
    {seen, errors}
  end

  # A pytest `checker` file is an output, reserved the same way as
  # the `.h` beside a C target.
  defp reserve_header(%{kind: :pytest, checker: rel}, index, root, seen) when is_binary(rel) do
    {_rel, errors, seen} = validate_target(rel, index, root, seen)
    {seen, errors}
  end

  defp reserve_header(%{kind: :core, validate: true, target: rel}, index, root, seen) do
    cert = rel <> ".cert.muro"
    {_cert, errors, seen} = validate_target(cert, index, root, seen)
    {seen, errors}
  end

  defp reserve_header(_entry, _index, _root, seen), do: {seen, []}

  defp alias_atom?(module) when is_atom(module) do
    Macro.classify_atom(module) == :alias and
      inspect(module) =~ ~r/\A[A-Z][A-Za-z0-9]*(\.[A-Z][A-Za-z0-9]*)*\z/
  end

  defp alias_atom?(_module), do: false

  defp normalize_inside(_root, path) when not is_binary(path), do: :bad

  defp normalize_inside(root, path) do
    cond do
      path == "" ->
        :bad

      String.contains?(path, ["\n", "\r", <<0>>]) ->
        :bad

      Path.type(path) != :relative ->
        {:error, :outside}

      true ->
        root = Path.expand(root)
        absolute = Path.expand(path, root)

        case Path.relative_to(absolute, root) do
          "." ->
            {:error, :outside}

          ^absolute ->
            {:error, :outside}

          relative ->
            slash = String.replace(relative, "\\", "/")

            if slash == "" or String.starts_with?(slash, "..") do
              {:error, :outside}
            else
              {:ok, slash}
            end
        end
    end
  end

  defp project_dir do
    Mix.Project.project_file() |> Path.dirname() |> Path.expand()
  end

  defp inside?(path, dir) do
    String.starts_with?(path, dir <> "/")
  end

  # `/var` on macOS is a symlink to `/private/var`. Mix reports the
  # project file through the resolved path, and `System.tmp_dir/0`
  # does not. Compare and join through one form so both names are
  # the same directory. `canonical/1` is that form.
  defp resolve_links([], acc, _depth), do: acc
  defp resolve_links(parts, acc, 0), do: Enum.reverse(parts) ++ acc

  defp resolve_links([part | rest], acc, depth) do
    next = [part | acc] |> Enum.reverse() |> Path.join()

    case File.read_link(next) do
      {:ok, target} ->
        target =
          if Path.type(target) == :absolute do
            target
          else
            Path.expand(target, Path.dirname(next))
          end

        resolve_links(Path.split(target) ++ rest, [], depth - 1)

      {:error, _reason} ->
        resolve_links(rest, [part | acc], depth)
    end
  end
end
