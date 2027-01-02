defmodule Muro.Load do
  @moduledoc """
  Resolve `import` for a file.

  The string is the file. A relative path is relative to the importing
  file. There is no load path. The imported file is checked once in
  this load: a file reached by two imports is joined once and checked
  once. That check is of the file and what it imports, the same check
  the file gets alone, so a later import of the same bytes returns the
  book already checked. The importer is then checked over the whole
  joined book, imported definitions included, so a name that means one
  thing inside the imported file and another in the importer, such as a
  prelude name the importer redefines, is judged in the importer's scope.
  A book that still has a param is not stored: it is checked where an
  importer supplies the param.
  Evidence stays in that book; emit drops it, as it drops any evidence.

  Imports written in one file are loaded concurrently. Their books are
  joined in the order the imports are written, and the first error in
  that order is the one reported. A file reached by two of those imports
  is still checked once. When two imports need each other, that list is
  walked in order instead, so the cycle is the cycle the ordered walk
  finds.

  `import "pkg:name/file.muro"` loads `<root>/muro_deps/name/file.muro`.
  The root is the `root:` option, or the nearest ancestor of the entry
  book that contains `muro.exs` or `mix.exs`. The file's bytes are
  hashed once and must match `muro.lock`. This module does not fetch
  and does not run git.

  `import "std:file.muro"` loads that book from `Muro.Std`, the copy
  compiled into the compiler. The id is `std:file.muro`, not a
  filesystem path, so the same import works from a Hex install, a
  Burrito binary, and this repo. A relative import inside a library
  book stays in the library. `..`, or a path that leaves the library,
  is refused. An unknown name is refused and the message lists
  `Muro.Std.names/0`. A library book reached by more than one import
  joins once, as a file does.

  A `param` is supplied by the declaration of the same name in the book
  that imports its file, with the same tag and a type that converts.
  A book with a param nobody supplied yet is checked where it is
  imported, and its params pass upward until one is supplied.

  `params: :open` checks that book anyway. Each remaining param is an
  assumption: it has a type and does not reduce. The default, and every
  caller except the exunit entry points, is `params: :closed`, which
  refuses a param nobody supplied. The message is
  `param <name> is supplied by a file that imports this one`.
  """

  alias Muro.{Check, CoreErlang, Parser, Prelude, Std}

  @dep_name ~r/\A[a-z][a-z0-9_]*\z/

  @doc """
  The importer's own entries, then each imported book, with `import`
  lines removed. `{:error, msg}` names a missing file, a cycle, a
  package whose bytes differ from `muro.lock`, or a name declared on
  both sides.
  """
  def file(path, opts \\ []) when is_binary(path) do
    case open(path, opts) do
      {:ok, flat, _lines} -> {:ok, flat}
      {:error, _} = err -> err
    end
  end

  @doc """
  `file/2`, and the `conforms to` lines for the packages the book
  loaded. `lines` is empty when the book imports no package.

  `params: :open` allows a book whose params are still unsupplied and
  checks them as assumptions. The default refuses that book.
  """
  def open(path, opts \\ []) when is_binary(path) do
    path = Path.expand(path)
    ctx = new_ctx(opts, path)

    try do
      case resolve(path, [], opts, ctx) do
        {:ok, flat, ctx} ->
          case all_supplied(flat, path, opts, ctx) do
            {:ok, flat} -> {:ok, Muro.Doc.strip(flat), conform_lines(ctx)}
            {:error, msg} -> {:error, note_packages(msg)}
          end

        {:error, msg} ->
          {:error, note_packages(msg)}

        {:conflict, _} ->
          # A conflict between parallel imports is settled by the ordered
          # walk before it leaves `load_all`. Should one still arrive, the
          # book is loaded again with no shared cache, which is one walk
          # in declaration order and reports what that walk reports.
          case resolve(path, [], opts, %{ctx | cache: nil}) do
            {:ok, flat, fresh} ->
              case all_supplied(flat, path, opts, fresh) do
                {:ok, flat} -> {:ok, Muro.Doc.strip(flat), conform_lines(fresh)}
                {:error, msg} -> {:error, note_packages(msg)}
              end

            {:error, msg} ->
              {:error, note_packages(msg)}
          end
      end
    after
      stop_cache(ctx)
    end
  end

  # Every declaration that fails, not the first one. `diagnose: true`
  # is removed before an import is loaded, so that import is checked
  # the ordinary way. The entry is still judged as one flat book.
  # A waiter that arrives while this walk holds the cache retries once,
  # the same way `open/2` retries a conflict.
  @doc false
  def diagnose(path, opts \\ []) when is_binary(path) do
    path = Path.expand(path)
    opts = Keyword.put(opts, :diagnose, true)
    ctx = new_ctx(opts, path)

    try do
      diagnose_once(resolve(path, [], opts, ctx), path, opts, ctx, true)
    after
      stop_cache(ctx)
    end
  end

  defp diagnose_once({:conflict, _}, path, opts, ctx, true) do
    fresh = %{ctx | cache: nil}
    diagnose_once(resolve(path, [], opts, fresh), path, opts, fresh, false)
  end

  defp diagnose_once({:conflict, _}, _path, _opts, _ctx, false) do
    {:error, "does not check"}
  end

  defp diagnose_once({:ok, flat, ctx}, path, opts, _start, _retry?) do
    case all_supplied(flat, path, opts, ctx) do
      {:ok, _flat} -> :ok
      {:error, msg} -> {:error, note_packages(msg)}
      {:failures, items} -> {:failures, note_items(items)}
    end
  end

  defp diagnose_once({:error, msg}, _path, _opts, _start, _retry?) do
    {:error, note_packages(msg)}
  end

  defp diagnose_once({:failures, items}, _path, _opts, _start, _retry?) do
    {:failures, note_items(items)}
  end

  @doc """
  Check `path` and return the surface declarations with the outcome.

  Always `{:ok, report}`. A refusal is a report whose `outcome` is
  `:refused`, not an error tuple, so a caller can print one document
  for a book that does not check. The report is not cached. Imports
  are checked the ordinary way, and `:diagnose` is not passed to them.

  `label` is the path a caller wants to show. It defaults to `path`.
  `decls` is the surface book, including imports, with each
  declaration's `:extent` still the parser's exclusive byte span.
  Prelude definitions are not included. `checked` is false when the
  book was refused before each declaration was judged. `axioms` is
  the dependency lines of definitions the entry file reaches that are
  not runs. The plain command prints those lines only when the book
  is accepted. This report keeps them when another declaration fails.
  """
  def survey(path, opts \\ []) when is_binary(path) do
    expanded = Path.expand(path)
    ctx = new_ctx(opts, expanded)

    try do
      case survey_once(expanded, opts, ctx, true) do
        {:ok, report} -> {:ok, report}
        {:conflict, _} -> {:ok, survey_blank(expanded, opts, ctx, "does not check")}
      end
    after
      stop_cache(ctx)
    end
  end

  defp survey_once(path, opts, ctx, retry?) do
    case survey_walk(path, opts, ctx) do
      {:conflict, _} when retry? -> survey_once(path, opts, %{ctx | cache: nil}, false)
      other -> other
    end
  end

  defp survey_walk(path, opts, ctx) do
    label = Keyword.get(opts, :label, path)
    opts = Keyword.drop(opts, [:label, :diagnose, :report])
    base = survey_blank(path, [{:label, label} | opts], ctx, nil)

    case read(path, ctx) do
      {:error, msg} ->
        {:ok, %{base | error: note_packages(msg)}}

      {:ok, src} ->
        base = %{base | src: src}

        case parse(src, path, ctx) do
          {:error, msg} ->
            {:ok, %{base | error: note_packages(msg)}}

          {:ok, parsed} ->
            own = Enum.map(parsed, &Map.put(&1, :file, path))

            case inline(parsed, path, [], opts, ctx) do
              {:conflict, _} = conflict ->
                conflict

              {:error, msg} ->
                {:ok, %{base | decls: own, error: note_packages(msg)}}

              {:ok, flat, ctx} ->
                case supply(flat, ctx) do
                  {:error, msg} ->
                    {:ok, %{base | decls: flat, error: note_packages(msg)}}

                  {:ok, {rest, checks}, ctx} ->
                    survey_supplied(rest, checks, path, opts, ctx, %{base | decls: flat})
                end
            end
        end
    end
  end

  defp survey_blank(path, opts, ctx, error) do
    %{
      given: Keyword.get(opts, :label, path),
      path: path,
      display: display(path, ctx),
      src: nil,
      decls: [],
      outcome: :refused,
      checked: false,
      error: error,
      failures: [],
      axioms: []
    }
  end

  defp survey_supplied(flat, checks, path, opts, ctx, base) do
    params = Enum.filter(flat, &param?/1)

    cond do
      params != [] and Keyword.get(opts, :params) != :open and Keyword.get(opts, :check) != false ->
        msg =
          Enum.map_join(params, "\n", fn p ->
            "#{site(p, ctx)}param #{p.name} is supplied by a file that imports this one"
          end)

        {:ok, %{base | decls: flat, error: note_packages(msg)}}

      Keyword.get(opts, :check) == false ->
        {:ok, %{base | decls: flat, outcome: :accepted}}

      true ->
        survey_judge(flat ++ checks, path, opts, ctx, %{base | decls: flat})
    end
  end

  defp survey_judge(book, path, opts, ctx, base) do
    judged = Enum.map(book, &relocate(&1, path, ctx))
    decls = Enum.map(base.decls, &relocate(&1, path, ctx))
    Check.begin_meeting_graphs()

    try do
      case Check.failure_report(Prelude.for_check(judged), Keyword.put(opts, :entry, path)) do
        :ok ->
          axioms = Check.axiom_lines()

          case Muro.Emit.elixir_clash(judged) do
            :ok ->
              {:ok, %{base | decls: decls, outcome: :accepted, checked: true, axioms: axioms}}

            {:error, msg} ->
              {:ok,
               %{
                 base
                 | decls: decls,
                   outcome: :refused,
                   checked: true,
                   error: note_packages(prefix_locs(msg, path, ctx)),
                   axioms: axioms
               }}
          end

        {:error, msg} ->
          {:ok, %{base | decls: decls, error: note_packages(prefix_locs(msg, path, ctx))}}

        {:failures, items} ->
          items =
            Enum.map(items, fn item ->
              %{item | message: note_packages(prefix_locs(item.message, path, ctx))}
            end)

          {:ok,
           %{
             base
             | decls: decls,
               checked: true,
               failures: items,
               axioms: Check.kept_axiom_lines()
           }}
      end
    after
      _ = Check.take_meeting_graphs()
    end
  end

  defp note_items(items) do
    Enum.map(items, fn item -> %{item | message: note_packages(item.message)} end)
  end

  @doc """
  Absolute paths of the files `path` imports directly, in declaration
  order.

  A path is listed once, the first time it appears. The book's own path
  is not listed. Imports of those files are not followed. `{:error, msg}`
  when `path` does not parse. This does not check the book.
  """
  def direct_imports(path, opts \\ []) when is_binary(path) do
    path = Path.expand(path)
    ctx = new_ctx(opts, path)

    try do
      direct_imports_in(path, ctx)
    after
      stop_cache(ctx)
    end
  end

  defp direct_imports_in(path, ctx) do
    with {:ok, src} <- read(path, ctx),
         {:ok, parsed} <- parse(src, path, ctx) do
      paths =
        parsed
        |> Enum.filter(&(Map.get(&1, :kind) == :import))
        |> Enum.map(&Map.put(&1, :file, path))
        |> Enum.reduce([], fn imp, acc ->
          case import_target(imp, ctx) do
            {:ok, target} ->
              target = canon_target(target)
              if target in acc, do: acc, else: acc ++ [target]

            {:error, _} ->
              acc
          end
        end)

      {:ok, paths}
    end
  end

  @doc false
  def classify_import("std:" <> rest) do
    case Std.classify(rest) do
      {:ok, name} -> {:std, name}
      :escape -> :std_escape
    end
  end

  def classify_import("core-erlang:" <> rest) do
    case CoreErlang.classify(rest) do
      {:ok, name} -> {:core_erlang, name}
      :escape -> :core_erlang_escape
    end
  end

  def classify_import("pkg:" <> rest), do: classify_pkg(rest)
  def classify_import(path) when is_binary(path), do: :relative

  # A library id is not a filesystem path. Expanding it would look for
  # a file named `std:le.muro` in the working directory.
  defp canon_target(path) do
    if virtual_id?(path), do: path, else: Path.expand(path)
  end

  defp virtual_id?(path), do: Std.std_id?(path) or CoreErlang.id?(path)

  defp new_ctx(opts, path) do
    looked = if File.dir?(path), do: path, else: Path.dirname(path)

    root =
      case Keyword.get(opts, :root) do
        r when is_binary(r) -> Muro.Manifest.canonical(r)
        _ -> Muro.Manifest.find_root(path)
      end

    sources = normalize_sources(Keyword.get(opts, :sources))

    %{
      root: root,
      looked: looked,
      sources: sources,
      deps: :unset,
      lock: :unset,
      manifest: nil,
      packages: %{},
      checked: %{},
      cache: spawn_link(fn -> cache_loop(%{}, %{}) end)
    }
  end

  defp normalize_sources(sources) when is_map(sources) do
    Enum.reduce(sources, %{}, fn
      {k, v}, acc when is_binary(k) and is_binary(v) ->
        expanded = canon_target(k)
        acc = Map.put(acc, expanded, v)

        if virtual_id?(expanded) do
          acc
        else
          Map.put(acc, Muro.Manifest.canonical(expanded), v)
        end

      _, acc ->
        acc
    end)
  end

  defp normalize_sources(_), do: %{}

  defp resolve(path, stack, opts, ctx) do
    if path in stack do
      {:error, cycle(stack, path, ctx)}
    else
      case maybe_package(path, ctx) do
        {:package, name, rel, ctx} -> resolve_package(path, name, rel, stack, opts, ctx)
        {:ordinary, ctx} -> resolve_ordinary(path, stack, opts, ctx)
        {:error, _} = err -> err
      end
    end
  end

  defp resolve_ordinary(path, stack, opts, ctx) do
    if Map.has_key?(ctx.sources, path) or File.regular?(path) do
      with {:ok, src} <- read(path, ctx) do
        load_source(path, src, stack, opts, ctx)
      end
    else
      {:error, "missing file #{display(path, ctx)}"}
    end
  end

  defp resolve_package(path, name, rel, stack, opts, ctx) do
    with {:ok, ctx} <- ensure_lock(ctx),
         :ok <- require_source(ctx, name),
         {:ok, expected} <- require_locked(ctx, name, rel),
         {:ok, bytes} <- read_locked(path, name, rel),
         :ok <- require_hash(name, rel, bytes, expected),
         {:ok, book, ctx} <- load_source(path, bytes, stack, opts, ctx) do
      {:ok, book, remember(ctx, path, name, rel, bytes)}
    end
  end

  defp maybe_package(path, ctx) do
    case package_identity(path, ctx) do
      :no ->
        {:ordinary, ctx}

      {name, rel} ->
        with {:ok, ctx} <- ensure_deps(ctx) do
          if dep?(ctx, name) do
            {:package, name, rel, ctx}
          else
            {:ordinary, ctx}
          end
        end
    end
  end

  defp package_identity(_path, %{root: nil}), do: :no

  defp package_identity(path, %{root: root}) do
    if String.contains?(path, "/muro_deps/") or String.contains?(path, "\\muro_deps\\") do
      package_under(path, root)
    else
      :no
    end
  end

  defp package_under(path, root) do
    base = Muro.Manifest.canonical(Path.join(root, "muro_deps"))
    full = Muro.Manifest.canonical(path)
    prefix = base <> "/"

    if String.starts_with?(full, prefix) do
      rest = String.replace_prefix(full, prefix, "")

      case String.split(rest, "/", parts: 2) do
        [name, rel] ->
          if name_ok?(name) and rel != "" do
            {name, rel}
          else
            :no
          end

        _other ->
          :no
      end
    else
      :no
    end
  end

  # A book with a param nobody supplied yet is checked where it is
  # imported, once its params are definitions. `check: false` is the
  # gen `--skip-check` path: the caller already type-checked, so this
  # load does not call the checker. The default checks.
  defp check_supplied(flat, checks, path, opts, ctx) do
    cond do
      Keyword.get(opts, :check) == false -> {:ok, %{}}
      Enum.any?(flat, &param?/1) -> {:ok, %{}}
      true -> check(flat ++ checks, path, opts, ctx)
    end
  end

  defp param?(d), do: Map.get(d, :kind) == :param

  # A param is supplied by the declaration of the same name in the book
  # that imports it. Its type is checked by a definition of that type
  # whose body is the name; the definition is checked, never returned.
  defp supply(flat, ctx) do
    {params, rest} = Enum.split_with(flat, &param?/1)
    decls = index(rest)

    result =
      Enum.reduce_while(params, {:ok, {rest, []}}, fn p, {:ok, {book, checks}} ->
        case Map.fetch(decls, p.name) do
          :error ->
            {:cont, {:ok, {book ++ [p], checks}}}

          {:ok, d} ->
            cond do
              Map.get(d, :file) == Map.get(p, :file) ->
                {:halt,
                 {:error,
                  "#{site(p, ctx)}duplicate name #{p.name}\n#{site(d, ctx)}duplicate name #{p.name}"}}

              decl_mode(d) != p.mode ->
                {:halt,
                 {:error,
                  "#{site(d, ctx)}#{p.name} is #{decl_mode(d)}; the param it supplies is #{p.mode}\n" <>
                    "#{site(p, ctx)}param #{p.name} : #{p.mode}"}}

              true ->
                {:cont, {:ok, {book, checks ++ [param_check(p)]}}}
            end
        end
      end)

    case result do
      {:ok, pair} -> {:ok, pair, ctx}
      {:error, _} = err -> err
    end
  end

  defp decl_mode(%{kind: :data}), do: :spec
  defp decl_mode(d), do: Map.get(d, :mode)

  defp param_check(p) do
    p
    |> Map.take([:mode, :export, :type, :loc, :file])
    |> Map.merge(%{name: "#{p.name} (param)", body: {:var, p.name}})
  end

  # `params: :open` checks the book with the remaining params as
  # assumptions. Every other caller still refuses them, with the same
  # message as before.
  defp all_supplied(flat, path, opts, ctx) do
    case Enum.filter(flat, &param?/1) do
      [] ->
        {:ok, flat}

      ps ->
        cond do
          Keyword.get(opts, :check) == false ->
            {:ok, flat}

          Keyword.get(opts, :params) == :open ->
            case check(flat, path, opts, ctx) do
              {:ok, graphs} -> {:ok, Check.stamp_meeting_graphs(flat, graphs)}
              {:error, _} = err -> err
              {:failures, _} = failures -> failures
            end

          true ->
            {:error,
             Enum.map_join(ps, "\n", fn p ->
               "#{site(p, ctx)}param #{p.name} is supplied by a file that imports this one"
             end)}
        end
    end
  end

  defp import_target(imp, ctx) do
    case classify_import(imp.path) do
      {:pkg, name, rel} ->
        if ctx.root == nil do
          {:error, :no_root}
        else
          {:ok, Path.join([ctx.root, "muro_deps", name | String.split(rel, "/")])}
        end

      {:std, name} ->
        {:ok, Std.id(name)}

      {:core_erlang, name} ->
        {:ok, CoreErlang.id(name)}

      :std_escape ->
        {:error, :bad}

      :core_erlang_escape ->
        {:error, :bad}

      :relative ->
        cond do
          Std.std_id?(imp.file) ->
            case Std.relative(imp.file, imp.path) do
              {:ok, name} -> {:ok, Std.id(name)}
              :escape -> {:error, :bad}
            end

          CoreErlang.id?(imp.file) ->
            case CoreErlang.relative(imp.file, imp.path) do
              {:ok, name} -> {:ok, CoreErlang.id(name)}
              :escape -> {:error, :bad}
            end

          true ->
            {:ok, Path.expand(imp.path, Path.dirname(imp.file))}
        end

      :bad ->
        {:error, :bad}
    end
  end

  defp read(path, ctx) do
    case Map.fetch(ctx.sources, path) do
      {:ok, src} ->
        {:ok, src}

      :error ->
        case File.read(path) do
          {:ok, src} -> {:ok, src}
          {:error, _} -> {:error, "missing file #{display(path, ctx)}"}
        end
    end
  end

  defp read_locked(path, name, rel) do
    case File.read(path) do
      {:ok, bytes} -> {:ok, bytes}
      {:error, _} -> {:error, "#{pkg_display(name, rel)} is missing; run mix muro.deps.get"}
    end
  end

  defp parse(src, "std:" <> name = path, ctx) do
    result =
      if not Map.has_key?(ctx.sources, path) and Std.source(name) == {:ok, src} do
        Std.book(name)
      else
        Parser.parse(src)
      end

    case result do
      {:ok, book} -> {:ok, book}
      {:error, msg} -> {:error, prefix_locs(msg, path, ctx)}
    end
  end

  defp parse(src, path, ctx) do
    case Parser.parse(src) do
      {:ok, book} -> {:ok, book}
      {:error, msg} -> {:error, prefix_locs(msg, path, ctx)}
    end
  end

  defp check(book, path, opts, ctx) do
    book = Enum.map(book, &relocate(&1, path, ctx))
    Check.begin_meeting_graphs()

    if Keyword.get(opts, :diagnose, false) do
      diagnose_check(book, path, opts, ctx)
    else
      case Check.check_sig(Prelude.for_check(book), Keyword.put(opts, :entry, path)) do
        :ok ->
          case Muro.Emit.elixir_clash(book) do
            :ok ->
              {:ok, Check.take_meeting_graphs()}

            {:error, msg} ->
              Check.take_meeting_graphs()
              {:error, prefix_locs(msg, path, ctx)}
          end

        {:error, msg} ->
          Check.take_meeting_graphs()
          {:error, prefix_locs(msg, path, ctx)}
      end
    end
  end

  defp diagnose_check(book, path, opts, ctx) do
    case Check.failure_report(Prelude.for_check(book), Keyword.put(opts, :entry, path)) do
      :ok ->
        case Muro.Emit.elixir_clash(book) do
          :ok ->
            {:ok, Check.take_meeting_graphs()}

          {:error, msg} ->
            Check.take_meeting_graphs()
            {:failures, [%{name: nil, kind: nil, message: prefix_locs(msg, path, ctx)}]}
        end

      {:error, msg} ->
        Check.take_meeting_graphs()
        {:error, prefix_locs(msg, path, ctx)}

      {:failures, items} ->
        Check.take_meeting_graphs()

        {:failures,
         Enum.map(items, fn item -> %{item | message: prefix_locs(item.message, path, ctx)} end)}
    end
  end

  # An entry from another file reports at its own file.
  defp relocate(%{file: file, loc: {line, col}} = d, path, ctx) when file != path,
    do: %{d | loc: {display(file, ctx), line, col}}

  defp relocate(d, _path, _ctx), do: d

  defp inline(entries, path, stack, opts, ctx) do
    entries = Enum.map(entries, &Map.put(&1, :file, path))
    {own, imps} = Enum.split_with(entries, &(Map.get(&1, :kind) != :import))

    with :ok <- own_clashes(own, ctx),
         {:ok, loaded, ctx} <- load_all(imps, [path | stack], opts, ctx),
         :ok <- clashes(own, loaded, ctx) do
      {:ok, own ++ Enum.uniq_by(Enum.concat(loaded), &origin/1), ctx}
    end
  end

  # `index/1` keeps the first declaration of a name. A second declaration
  # in this same file would otherwise disappear, and the later refusal
  # would name neither site. Report both sites before imports are loaded.
  defp own_clashes(entries, ctx) do
    Enum.reduce_while(entries, {:ok, %{}}, fn d, {:ok, seen} ->
      case take_own(seen, d, decl_names(d), ctx) do
        {:ok, seen1} -> {:cont, {:ok, seen1}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, _} -> :ok
      {:error, _} = err -> err
    end
  end

  defp take_own(seen, _d, [], _ctx), do: {:ok, seen}

  defp take_own(seen, d, [name | names], ctx) do
    case Map.fetch(seen, name) do
      {:ok, prev} ->
        {:error,
         "#{site(prev, ctx)}duplicate name #{name}\n#{site(d, ctx)}duplicate name #{name}"}

      :error ->
        take_own(Map.put(seen, name, d), d, names, ctx)
    end
  end

  # A file reached by two imports brings the same entries twice.
  # Surface desugaring (such as `quotient`) emits multiple declarations
  # sharing one source `{file, loc}`, so include `kind` and `name`.
  defp origin(d),
    do: {Map.get(d, :file), Map.get(d, :loc), Map.get(d, :kind, :def), Map.get(d, :name)}

  # One import stays on this process. Two or more run at the same time.
  # `ordered: true` joins their books in the order the imports are
  # written, not in the order the loads finish. A file still in this
  # load is taken from the shared cache, so a diamond checks it once.
  # If one import is waiting on a file the other is loading, and that
  # other import is waiting back, the ordered walk below runs instead.
  # The cycle it reports is the cycle a single walk finds.
  defp load_all([], _stack, _opts, ctx), do: {:ok, [], ctx}

  defp load_all([imp], stack, opts, ctx) do
    case resolve_import(imp, stack, opts, ctx) do
      {:ok, book, ctx} -> {:ok, [book], ctx}
      other -> other
    end
  end

  # With no shared cache the imports load one after another, so a walk
  # that settles a conflict never starts parallel loads of its own.
  defp load_all(imps, stack, opts, %{cache: nil} = ctx), do: load_all_seq(imps, stack, opts, ctx)

  defp load_all(imps, stack, opts, ctx) do
    watch = watch_flags()

    results =
      imps
      |> Task.async_stream(
        fn imp ->
          put_watch(watch)
          resolve_import(imp, stack, opts, ctx)
        end,
        ordered: true,
        timeout: :infinity,
        max_concurrency: max(System.schedulers_online(), 1)
      )
      |> Enum.map(fn
        {:ok, result} -> result
        {:exit, reason} -> exit(reason)
      end)

    if Enum.any?(results, &match?({:conflict, _}, &1)) do
      # The ordered walk runs with no shared cache. A key the parallel
      # loads left conflicted, or still held by a load that has not
      # returned, is then checked by this walk itself, and no conflict
      # can come back from it.
      case load_all_seq(imps, stack, opts, %{ctx | cache: nil}) do
        {:ok, books, seq_ctx} -> {:ok, books, %{seq_ctx | cache: ctx.cache}}
        other -> other
      end
    else
      join_loaded(results, ctx)
    end
  end

  defp load_all_seq(imps, stack, opts, ctx) do
    Enum.reduce_while(imps, {:ok, [], ctx}, fn imp, {:ok, acc, ctx} ->
      case resolve_import(imp, stack, opts, ctx) do
        {:ok, book, ctx} -> {:cont, {:ok, acc ++ [book], ctx}}
        {:error, _} = err -> {:halt, err}
        {:conflict, _} = conflict -> {:halt, conflict}
      end
    end)
  end

  defp join_loaded(results, ctx) do
    Enum.reduce_while(results, {:ok, [], ctx}, fn
      {:ok, book, child}, {:ok, books, ctx} ->
        {:cont, {:ok, books ++ [book], merge_ctx(ctx, child)}}

      {:error, _} = err, _acc ->
        {:halt, err}

      {:conflict, _} = conflict, _acc ->
        {:halt, conflict}
    end)
  end

  # The earlier import wins a key both sides stored. A key only the
  # later import stored is kept. `:unset` lock and dep state takes a
  # side that loaded them. The cache process stays the one this load
  # started with.
  defp merge_ctx(acc, child) do
    %{
      acc
      | deps: prefer_set(acc.deps, child.deps),
        lock: prefer_set(acc.lock, child.lock),
        manifest: acc.manifest || child.manifest,
        packages: Map.merge(child.packages, acc.packages),
        checked: Map.merge(child.checked, acc.checked)
    }
  end

  defp prefer_set(:unset, other), do: other
  defp prefer_set(value, _other), do: value

  # Tests count checks on the process that set the flag. A task does
  # not see that process dictionary, so the flag is copied in.
  @watch_keys [:muro_load_watch, :muro_check_watch, :muro_gen_watch]

  defp watch_flags do
    Enum.flat_map(@watch_keys, fn key ->
      case Process.get(key) do
        nil -> []
        value -> [{key, value}]
      end
    end)
  end

  defp put_watch(flags) do
    Enum.each(flags, fn {key, value} -> Process.put(key, value) end)
  end

  defp stop_cache(%{cache: pid}) when is_pid(pid) do
    if Process.alive?(pid) do
      send(pid, {:stop, self()})

      receive do
        :cache_stopped -> :ok
      after
        5_000 ->
          Process.unlink(pid)
          Process.exit(pid, :kill)
          :ok
      end
    else
      :ok
    end
  end

  defp cache_claim(%{cache: nil}, _key), do: :go

  defp cache_claim(ctx, key) do
    send(ctx.cache, {:claim, key, self()})

    receive do
      {:cache, ^key, msg} -> msg
    end
  end

  defp cache_finish(%{cache: nil}, _key, _result), do: :ok

  defp cache_finish(ctx, key, result) do
    send(ctx.cache, {:finish, key, self(), finish_outcome(key, result)})

    receive do
      {:cache_finished, ^key} -> :ok
    end
  end

  defp finish_outcome(key, {:ok, book, new_ctx}) do
    case Map.fetch(new_ctx.checked, key) do
      {:ok, stored} -> {:ready, stored}
      :error -> {:transient, book}
    end
  end

  defp finish_outcome(_key, {:error, msg}), do: {:error, msg}
  defp finish_outcome(_key, {:conflict, _}), do: :conflict
  # The caller of `load_fresh` already holds the failures. A waiter
  # retries once, as it does for a cross-import conflict.
  defp finish_outcome(_key, {:failures, _items}), do: :conflict
  defp finish_outcome(_key, _other), do: :conflict

  # `table` holds ready books and claims in progress. `waits` is who is
  # blocked on whose claim. `mons` watches a process that holds a claim.
  defp cache_loop(table, waits, mons \\ %{}) do
    receive do
      {:claim, key, from} ->
        claim_key(table, waits, mons, key, from)

      {:finish, key, from, outcome} ->
        finish_key(table, waits, mons, key, from, outcome)

      {:DOWN, _ref, :process, pid, _reason} ->
        owner_down(table, waits, mons, pid)

      {:stop, from} ->
        send(from, :cache_stopped)
    end
  end

  defp claim_key(table, waits, mons, key, from) do
    case Map.get(table, key) do
      nil ->
        send(from, {:cache, key, :go})
        table = Map.put(table, key, {:pending, from, []})
        cache_loop(table, waits, monitor_owner(mons, from))

      {:ready, book} ->
        send(from, {:cache, key, {:ready, book}})
        cache_loop(table, waits, mons)

      {:conflict, :cross} ->
        send(from, {:cache, key, {:conflict, :cross}})
        cache_loop(table, waits, mons)

      {:pending, owner, waiters} ->
        if owner == from or waits_for?(owner, from, waits, MapSet.new()) do
          break_cycle(table, waits, mons, key, from, owner)
        else
          waits = Map.put(waits, from, owner)
          table = Map.put(table, key, {:pending, owner, [from | waiters]})
          cache_loop(table, waits, mons)
        end
    end
  end

  defp monitor_owner(mons, pid) do
    if Map.has_key?(mons, pid), do: mons, else: Map.put(mons, pid, Process.monitor(pid))
  end

  defp waits_for?(pid, target, waits, seen) do
    cond do
      MapSet.member?(seen, pid) ->
        false

      true ->
        case Map.get(waits, pid) do
          nil -> false
          ^target -> true
          next -> waits_for?(next, target, waits, MapSet.put(seen, pid))
        end
    end
  end

  defp break_cycle(table, waits, mons, key, from, owner) do
    pids = MapSet.new(cycle_members(from, owner, waits))

    # A broken key stays in the table as conflicted. Its owner may still
    # be checking it, so the key is not freed for a new claim: a later
    # claim on it gets the conflict, and the ordered walk checks it.
    {table, notes} =
      Enum.reduce(table, {table, []}, fn
        {k, {:pending, owner_pid, waiters}}, {table, notes} ->
          if MapSet.member?(pids, owner_pid) do
            {Map.put(table, k, {:conflict, :cross}), [{k, waiters} | notes]}
          else
            {table, notes}
          end

        _, acc ->
          acc
      end)

    notified =
      Enum.reduce(notes, MapSet.new(), fn {k, waiters}, notified ->
        Enum.reduce(waiters, notified, fn waiter, notified ->
          send(waiter, {:cache, k, {:conflict, :cross}})
          MapSet.put(notified, waiter)
        end)
      end)

    unless MapSet.member?(notified, from) do
      send(from, {:cache, key, {:conflict, :cross}})
    end

    waits = Map.drop(waits, MapSet.to_list(MapSet.put(notified, from)) ++ MapSet.to_list(pids))
    cache_loop(table, waits, mons)
  end

  defp cycle_members(from, owner, waits) do
    walk_cycle(owner, from, waits, [from])
  end

  defp walk_cycle(current, target, waits, acc) do
    acc = [current | acc]

    if current == target do
      acc
    else
      walk_cycle(Map.fetch!(waits, current), target, waits, acc)
    end
  end

  defp finish_key(table, waits, mons, key, from, outcome) do
    case Map.get(table, key) do
      {:pending, ^from, waiters} ->
        {table, msg} =
          case outcome do
            {:ready, book} -> {Map.put(table, key, {:ready, book}), {:ready, book}}
            {:transient, book} -> {Map.delete(table, key), {:transient, book}}
            {:error, err} -> {Map.delete(table, key), {:error, err}}
            :conflict -> {Map.delete(table, key), {:conflict, :cross}}
          end

        Enum.each(waiters, fn waiter -> send(waiter, {:cache, key, msg}) end)
        send(from, {:cache_finished, key})
        cache_loop(table, Map.delete(waits, from), mons)

      _other ->
        send(from, {:cache_finished, key})
        cache_loop(table, waits, mons)
    end
  end

  defp owner_down(table, waits, mons, pid) do
    mons = Map.delete(mons, pid)
    waits = Map.delete(waits, pid)

    {table, woken} =
      Enum.reduce(table, {table, []}, fn
        {key, {:pending, ^pid, waiters}}, {table, woken} ->
          {Map.delete(table, key), [{key, waiters} | woken]}

        _, acc ->
          acc
      end)

    Enum.each(woken, fn {key, waiters} ->
      Enum.each(waiters, fn waiter -> send(waiter, {:cache, key, {:conflict, :cross}}) end)
    end)

    cache_loop(table, waits, mons)
  end

  defp resolve_import(imp, stack, opts, ctx) do
    case classify_import(imp.path) do
      {:pkg, name, rel} ->
        resolve_pkg(imp, name, rel, stack, opts, ctx)

      {:std, name} ->
        resolve_std(imp, name, stack, opts, ctx)

      {:core_erlang, name} ->
        resolve_core_erlang(imp, name, stack, opts, ctx)

      :std_escape ->
        {:error, leaves_stdlib(imp, ctx)}

      :core_erlang_escape ->
        {:error, "#{site(imp, ctx)}import \"#{imp.path}\" leaves the core-erlang library"}

      :bad ->
        {:error, "#{site(imp, ctx)}bad package import \"#{imp.path}\""}

      :relative ->
        cond do
          Std.std_id?(imp.file) ->
            case Std.relative(imp.file, imp.path) do
              {:ok, name} -> resolve_std(imp, name, stack, opts, ctx)
              :escape -> {:error, leaves_stdlib(imp, ctx)}
            end

          CoreErlang.id?(imp.file) ->
            case CoreErlang.relative(imp.file, imp.path) do
              {:ok, name} ->
                resolve_core_erlang(imp, name, stack, opts, ctx)

              :escape ->
                {:error, "#{site(imp, ctx)}import \"#{imp.path}\" leaves the core-erlang library"}
            end

          true ->
            full = Path.expand(imp.path, Path.dirname(imp.file))

            case stays_in_package(imp, full, ctx) do
              :ok -> resolve(full, stack, opts, ctx)
              {:error, _} = err -> err
            end
        end
    end
  end

  # The book is the embedded source. Its file id is `std:<name>`, which
  # is what a nested import, a cycle, and a second import all see.
  defp resolve_std(imp, name, stack, opts, ctx) do
    id = Std.id(name)

    cond do
      id in stack ->
        {:error, cycle(stack, id, ctx)}

      true ->
        case Std.source(name) do
          :error ->
            {:error, unknown_std(imp, name, ctx)}

          {:ok, bytes} ->
            load_embedded(id, bytes, stack, opts, ctx)
        end
    end
  end

  defp resolve_core_erlang(imp, name, stack, opts, ctx) do
    id = CoreErlang.id(name)

    cond do
      id in stack ->
        {:error, cycle(stack, id, ctx)}

      true ->
        case CoreErlang.source(name) do
          :error ->
            books = Enum.join(CoreErlang.names(), ", ")

            {:error,
             "#{site(imp, ctx)}unknown core-erlang book \"#{name}\"\navailable books: #{books}"}

          {:ok, bytes} ->
            load_embedded(id, bytes, stack, opts, ctx)
        end
    end
  end

  defp load_embedded(id, bytes, stack, opts, ctx) do
    load_source(id, bytes, stack, opts, ctx)
  end

  # One check per file content in this load. The key is the path, the
  # bytes, and the options that change the verdict. The check is of the
  # file and what it imports, which is the check the file gets alone, so
  # a second import of the same file returns the book already checked.
  # A file that still has a param is not stored: it is checked when an
  # importer supplies the param. `check: false` does not store a verdict
  # either, and a refused book is not stored. The importer's own check
  # still covers every imported definition, so nothing is skipped there.
  defp load_source(path, src, stack, opts, ctx) do
    key = cache_key(path, src, opts)

    case Map.fetch(ctx.checked, key) do
      {:ok, book} ->
        {:ok, book, ctx}

      :error ->
        case cache_claim(ctx, key) do
          {:ready, book} ->
            {:ok, book, %{ctx | checked: Map.put(ctx.checked, key, book)}}

          {:transient, book} ->
            {:ok, book, ctx}

          {:error, msg} ->
            {:error, msg}

          {:conflict, _} = conflict ->
            conflict

          :go ->
            try do
              load_fresh(path, src, stack, opts, ctx, key)
            else
              result ->
                cache_finish(ctx, key, result)
                result
            catch
              kind, reason ->
                cache_finish(ctx, key, :conflict)
                :erlang.raise(kind, reason, __STACKTRACE__)
            end
        end
    end
  end

  defp load_fresh(path, src, stack, opts, ctx, key) do
    # Drop `diagnose` before the imports. The entry check below still
    # sees it, and judges the flat book once.
    with {:ok, parsed} <- parse(src, path, ctx),
         {:ok, flat, ctx} <- inline(parsed, path, stack, Keyword.delete(opts, :diagnose), ctx),
         {:ok, {flat, checks}, ctx} <- supply(flat, ctx),
         {:ok, graphs} <- check_supplied(flat, checks, path, opts, ctx) do
      book = Check.stamp_meeting_graphs(flat, graphs)
      {:ok, book, store_checked(ctx, key, book, flat, opts)}
    end
  end

  @doc false
  def cache_key(path, src, opts) do
    {
      path,
      Muro.Hash.sha256(src),
      Keyword.get(opts, :fuel, Check.default_fuel()),
      Keyword.get(opts, :params) == :open,
      Keyword.get(opts, :judge, true) != false
    }
  end

  defp store_checked(ctx, key, book, flat, opts) do
    if Keyword.get(opts, :check) == false or Enum.any?(flat, &param?/1) do
      ctx
    else
      %{ctx | checked: Map.put(ctx.checked, key, book)}
    end
  end

  defp unknown_std(imp, name, ctx) do
    books = Enum.join(Std.names(), ", ")
    "#{site(imp, ctx)}unknown standard library book \"#{name}\"\navailable books: #{books}"
  end

  defp leaves_stdlib(imp, ctx) do
    "#{site(imp, ctx)}import \"#{imp.path}\" leaves the standard library"
  end

  defp resolve_pkg(imp, name, rel, stack, opts, ctx) do
    if ctx.root == nil do
      {:error, no_manifest(imp, ctx)}
    else
      with {:ok, ctx} <- ensure_deps(ctx) do
        if dep?(ctx, name) do
          path = Path.join([ctx.root, "muro_deps", name | String.split(rel, "/")])
          resolve(path, stack, opts, ctx)
        else
          {:error, unknown_dep(imp, name, ctx)}
        end
      end
    end
  end

  defp stays_in_package(imp, full, ctx) do
    case package_identity(imp.file, ctx) do
      :no ->
        :ok

      {name, _rel} ->
        root = Muro.Manifest.canonical(Path.join([ctx.root, "muro_deps", name]))
        full_c = Muro.Manifest.canonical(full)

        if String.starts_with?(full_c, root <> "/") do
          :ok
        else
          {:error,
           "#{site(imp, ctx)}import \"#{imp.path}\" in package #{name} (#{display(imp.file, ctx)}) leaves the package for #{display(full, ctx)}"}
        end
    end
  end

  defp no_manifest(imp, ctx) do
    "#{site(imp, ctx)}no manifest found for package import \"#{imp.path}\" " <>
      "(looked for muro.exs or mix.exs from #{ctx.looked} upward)"
  end

  defp unknown_dep(imp, name, ctx) do
    file = ctx.manifest || "missing"
    "#{site(imp, ctx)}package #{name} is not in muro_deps: (manifest #{file})"
  end

  defp clashes(own, loaded, ctx) do
    seen = index(own)

    Enum.reduce_while(loaded, {:ok, seen}, fn book, {:ok, seen} ->
      case clash_book(seen, book, ctx) do
        {:ok, seen1} -> {:cont, {:ok, seen1}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, _} -> :ok
      {:error, _} = err -> err
    end
  end

  defp index(entries) do
    Enum.reduce(entries, %{}, fn d, seen ->
      Enum.reduce(decl_names(d), seen, fn name, seen -> Map.put_new(seen, name, d) end)
    end)
  end

  defp clash_book(seen, entries, ctx) do
    Enum.reduce_while(entries, {:ok, seen}, fn d, {:ok, seen} ->
      case clash_names(seen, d, decl_names(d), ctx) do
        {:ok, seen1} -> {:cont, {:ok, seen1}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp clash_names(seen, _d, [], _ctx), do: {:ok, seen}

  defp clash_names(seen, d, [name | names], ctx) do
    case Map.fetch(seen, name) do
      {:ok, prev} ->
        if origin(prev) == origin(d) do
          clash_names(seen, d, names, ctx)
        else
          {:error,
           "#{site(prev, ctx)}duplicate name #{name}\n#{site(d, ctx)}duplicate name #{name}"}
        end

      :error ->
        clash_names(Map.put(seen, name, d), d, names, ctx)
    end
  end

  defp decl_names(%{kind: :data, name: name, ctors: ctors}) do
    [name | Enum.map(ctors, & &1.name)]
  end

  defp decl_names(%{kind: :import}), do: []
  defp decl_names(%{kind: :doc}), do: []
  defp decl_names(%{kind: :param}), do: []
  defp decl_names(%{kind: :move}), do: []
  # Same name as the data type. Duplicate reprs are the checker's refusal.
  defp decl_names(%{kind: :repr}), do: []
  # A contract names a family that already has a name. It does not take one.
  defp decl_names(%{kind: :contract}), do: []
  defp decl_names(%{name: name}), do: [name]

  defp ensure_deps(%{deps: {:ok, _deps}} = ctx), do: {:ok, ctx}

  defp ensure_deps(%{deps: :unset, root: root} = ctx) do
    case Muro.Manifest.load_deps(root) do
      {:ok, deps} ->
        {:ok, %{ctx | deps: {:ok, deps}, manifest: Muro.Manifest.manifest_name(root)}}

      {:error, _} = err ->
        err
    end
  end

  defp ensure_lock(%{lock: {:ok, _map}} = ctx), do: {:ok, ctx}
  defp ensure_lock(%{lock: :missing} = ctx), do: {:ok, ctx}

  defp ensure_lock(%{lock: :unset, root: root} = ctx) when is_binary(root) do
    case File.read(Path.join(root, "muro.lock")) do
      {:error, :enoent} ->
        {:ok, %{ctx | lock: :missing}}

      {:ok, text} ->
        case Muro.Lock.decode(text) do
          {:ok, map} -> {:ok, %{ctx | lock: {:ok, map}}}
          {:error, _} = err -> err
        end

      {:error, reason} ->
        {:error, "muro.lock could not be read (#{inspect(reason)}); run mix muro.deps.get"}
    end
  end

  defp ensure_lock(ctx), do: {:ok, %{ctx | lock: :missing}}

  defp dep?(%{deps: {:ok, deps}}, name), do: Enum.any?(deps, &(&1.name == name))

  defp find_dep(%{deps: {:ok, deps}}, name), do: Enum.find(deps, &(&1.name == name))

  defp require_source(ctx, name) do
    case lock_entry(ctx, name) do
      {:ok, entry} ->
        dep = find_dep(ctx, name)

        if entry.source == dep.source do
          :ok
        else
          {:error,
           "muro.lock is out of date for #{name}: manifest says #{Muro.Lock.show(dep.source)}, " <>
             "lock has #{Muro.Lock.show(entry.source)}; run mix muro.deps.get"}
        end

      _other ->
        :ok
    end
  end

  defp require_locked(ctx, name, rel) do
    shown = pkg_display(name, rel)

    case ctx.lock do
      :missing ->
        {:error, "no muro.lock for package #{name} (#{shown}); run mix muro.deps.get"}

      {:ok, map} ->
        case Map.fetch(map, name) do
          :error ->
            {:error, "package #{name} (#{shown}) is not in muro.lock; run mix muro.deps.get"}

          {:ok, entry} ->
            case Map.fetch(entry.files, rel) do
              {:ok, hash} ->
                {:ok, hash}

              :error ->
                {:error, "#{shown} is not in muro.lock; run mix muro.deps.get"}
            end
        end
    end
  end

  defp lock_entry(%{lock: {:ok, map}}, name), do: Map.fetch(map, name)
  defp lock_entry(_ctx, _name), do: :error

  defp require_hash(name, rel, bytes, expected) do
    actual = Muro.Hash.sha256(bytes)

    if actual == expected do
      :ok
    else
      {:error,
       "#{pkg_display(name, rel)} changed since muro.lock (expected sha256 #{expected}, " <>
         "found sha256 #{actual}; run mix muro.deps.get to fetch it again)"}
    end
  end

  defp remember(ctx, path, name, rel, bytes) do
    {:ok, entry} = lock_entry(ctx, name)
    key = Muro.Manifest.canonical(path)

    packages =
      Map.put(ctx.packages, key, %{name: name, rel: rel, bytes: bytes, version: entry.version})

    %{ctx | packages: packages}
  end

  defp conform_lines(ctx) do
    ctx.packages
    |> Map.values()
    |> Enum.group_by(& &1.name)
    |> Enum.sort_by(fn {name, _files} -> name end)
    |> Enum.map(fn {name, files} ->
      [%{version: version} | _] = files
      payload = Enum.map(files, fn file -> {name <> "/" <> file.rel, file.bytes} end)
      "conforms to #{name} #{version} (sha256 #{Muro.Hash.files(payload)})"
    end)
  end

  defp classify_pkg(rest) do
    case String.split(rest, "/", parts: 2) do
      [name, path] ->
        if name_ok?(name) and pkg_path?(path) do
          {:pkg, name, path}
        else
          :bad
        end

      _other ->
        :bad
    end
  end

  defp name_ok?(name), do: Regex.match?(@dep_name, name)

  defp pkg_path?(path) do
    String.ends_with?(path, ".muro") and not String.contains?(path, "\\") and
      not String.contains?(path, "\n") and not String.starts_with?(path, "/") and
      segments_ok?(path)
  end

  defp segments_ok?(path) do
    segs = String.split(path, "/")
    segs != [] and Enum.all?(segs, fn seg -> seg not in ["", ".", ".."] end)
  end

  defp pkg_display(name, rel), do: "muro_deps/" <> name <> "/" <> rel

  defp note_packages(msg) do
    case Regex.run(~r/muro_deps\/([a-z][a-z0-9_]*)\/[^\s:]*\.muro:\d+:\d+:/, msg, return: :index) do
      [{start, _len}, {nstart, nlen}] ->
        name = binary_part(msg, nstart, nlen)
        prefix = binary_part(msg, 0, start)

        if String.contains?(prefix, "in package " <> name) do
          msg
        else
          prefix <>
            "in package " <> name <> "\n" <> binary_part(msg, start, byte_size(msg) - start)
        end

      _other ->
        msg
    end
  end

  defp site(d, ctx) do
    loc =
      case Map.get(d, :loc) do
        {line, col} -> "#{line}:#{col}: "
        _ -> ""
      end

    case Map.get(d, :file) do
      nil -> loc
      path -> "#{display(path, ctx)}:#{loc}"
    end
  end

  defp cycle(stack, path, ctx) do
    files =
      stack
      |> Enum.reverse()
      |> Enum.concat([path])
      |> Enum.map_join("\n", &display(&1, ctx))

    "import cycle\n#{files}"
  end

  defp prefix_locs(msg, path, ctx) do
    file = display(path, ctx)
    Regex.replace(~r/^(\d+:\d+:)/m, msg, "#{file}:\\1")
  end

  defp display("std:" <> _ = id, _ctx), do: id
  defp display("core-erlang:" <> _ = id, _ctx), do: id

  defp display(path, ctx) do
    case package_identity(path, ctx) do
      {name, rel} -> pkg_display(name, rel)
      :no -> cwd_display(path)
    end
  end

  defp cwd_display(path) do
    case Path.relative_to_cwd(path) do
      ^path -> path
      rel -> rel
    end
  end
end
