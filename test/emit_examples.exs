# The image of every example except a keyed family. A family is spec.
# The run backends omit it. Default Elixir emit and `--backend go` emit a
# dispatcher. This digest still excludes the family books: one hash
# covers every backend, and the other backends skip those files.
# keyed-slots.muro, keyed-commands.muro, keyed-release.muro,
# keyed-rollback.muro, and keyed-publish.muro are the family books. The C image of a session
# includes the step.
#
# What is compared
#
# `norm/1` strips the absolute working directory. Then:
#
# Raw bytes, comments included. CI runs this digest on Elixir 1.18.4
# (OTP 27.2) and Elixir 1.20.4 (OTP 28.1), and the Elixir job runs it
# again on Elixir 1.20.4 (OTP 29), over every example
# except the keyed family. The bytes match for `:elixir`, `:c`, `:rust`,
# `:zig`, `:asm`, `:js`, `:go`, `:lean`, `:haskell`, `:wgsl`, `:node`, `:mbi`, and
# `:exunit`. A change to the
# header comment in `Muro.Emit.emit_module/2` changes `:elixir` and fails
# the digest. `:node` and ExUnit `:source` are these raw bytes too.
#
# Parsed form, `:otp`. Elixir 1.18 breaks a line inside an
# inspected tuple that Elixir 1.20 keeps on one line, and Elixir 1.18
# stops `inspect` at 50 items while Elixir 1.20 stops at 200. Emitted
# data goes through `Muro.Emit.Order`, which prints the whole term and
# sorts maps, so those two versions hash the same image. The OTP image
# is inspected terms (`Muro.Emit.Otp`). On Elixir 1.20 those bytes
# differ between OTP 28 and OTP 29 before parsing.
# `Code.string_to_quoted_with_comments/2` (`columns: false`) drops that
# difference. Metadata is dropped, and map pairs are sorted by their
# external key. The comment texts are kept, in
# source order, and the line number is not, so a line break does not move
# the digest and a change to the generated comment does. A binary that
# does not start with `defmodule`, or that does not parse, stays raw.
# An error tuple stays raw.
#
# CI runs this digest on Elixir 1.18.4 (OTP 27.2) and Elixir 1.20.4
# (OTP 28.1). The visor matrix is those two. The Elixir job runs it
# again on Elixir 1.20.4 (OTP 29).
defmodule Muro.EmitExamples do
  # Family books are spec plus one dispatcher. The digest is every other example.
  @exclude [
    "keyed-slots.muro",
    "keyed-commands.muro",
    "keyed-release.muro",
    "keyed-rollback.muro",
    "keyed-publish.muro"
  ]

  def paths(root \\ "examples") do
    root
    |> Path.join("**/*.muro")
    |> Path.wildcard()
    |> Enum.sort()
    |> Enum.reject(fn path -> Enum.any?(@exclude, &String.ends_with?(path, &1)) end)
  end

  def lines(root \\ "examples") do
    lines_for(paths(root), root)
  end

  def lines_for(paths, root \\ "examples") when is_list(paths) do
    paths
    |> Enum.sort_by(fn path -> {-import_tree_bytes(path, MapSet.new()), path} end)
    |> Task.async_stream(
      fn path ->
        rel = Path.relative_to(path, root)
        if System.get_env("MURO_EMIT_DIGEST") == "1", do: IO.puts(:stderr, rel)
        {rel, line(path, root)}
      end,
      ordered: false,
      timeout: :infinity
    )
    |> Enum.map(fn {:ok, item} -> item end)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map(&elem(&1, 1))
  end

  def line(path, root \\ "examples") do
    rel = Path.relative_to(path, root)

    hash =
      path
      |> picture()
      |> canon_picture()
      |> :erlang.term_to_binary([:deterministic])
      |> sha()

    "#{hash}  #{rel}"
  end

  def picture(path) do
    stem = Path.basename(path, ".muro")
    closed = load(path, [])

    opened =
      case closed do
        {:ok, _} -> closed
        {:error, _} -> load(path, params: :open)
      end

    book = erased(closed)

    %{
      elixir: attempt(fn -> elixir(book, path) end),
      c: attempt(fn -> stem_render(&Muro.Emit.C.prepare/2, book, stem) end),
      rust: attempt(fn -> stem_render(&Muro.Emit.Rust.render/2, book, stem) end),
      zig: attempt(fn -> stem_render(&Muro.Emit.Zig.render/2, book, stem) end),
      asm: attempt(fn -> stem_render(&Muro.Emit.Asm.render/2, book, stem) end),
      js: attempt(fn -> js(book, stem, path) end),
      go: attempt(fn -> go(book, path) end),
      lean: attempt(fn -> lean(book, path) end),
      haskell: attempt(fn -> haskell(book, path) end),
      otp: attempt(fn -> stem_render(&Muro.Emit.Otp.render/2, book, stem) end),
      node: attempt(fn -> node(book, stem) end),
      mbi: attempt(fn -> mbi(closed) end),
      exunit: attempt(fn -> exunit(opened, path) end),
      wgsl: attempt(fn -> wgsl(book, stem) end)
    }
  end

  defp import_tree_bytes(path, seen) do
    expanded = Path.expand(path)

    if MapSet.member?(seen, expanded) do
      0
    else
      case File.read(expanded) do
        {:ok, src} ->
          seen1 = MapSet.put(seen, expanded)
          dir = Path.dirname(expanded)

          imp_bytes =
            Regex.scan(~r/^\s*import\s+"([^"]+)"/m, src)
            |> Enum.reduce(0, fn [_, target], acc ->
              if String.starts_with?(target, "std:") or String.starts_with?(target, "pkg:") do
                acc
              else
                acc + import_tree_bytes(Path.expand(target, dir), seen1)
              end
            end)

          byte_size(src) + imp_bytes

        {:error, _} ->
          0
      end
    end
  end

  defp load(path, opts) do
    case Muro.Load.file(path, opts) do
      {:ok, book} -> {:ok, book}
      {:error, msg} -> {:error, msg}
    end
  end

  defp erased({:ok, book}), do: {:ok, book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()}
  defp erased(other), do: other

  defp elixir({:error, msg}, _path), do: {:error, msg}

  defp elixir({:ok, book}, path) do
    case Muro.Emit.refuse_elixir_may_fail(book, path) do
      :ok -> {:ok, Muro.Emit.emit_module(Muro.Emit.elixir_module(path), book, path: path)}
      other -> other
    end
  end

  # C's prepare returns the header, the source, and the NIF signatures.
  # The signatures are not the file. The header and the source are.
  defp stem_render(_fun, {:error, msg}, _stem), do: {:error, msg}

  defp stem_render(fun, {:ok, book}, stem) do
    case fun.(book, stem) do
      {:ok, header, source, _sigs} -> {:ok, header, source}
      other -> other
    end
  end

  defp js({:error, msg}, _stem, _path), do: {:error, msg}
  defp js({:ok, book}, stem, path), do: Muro.Emit.JS.render(book, stem, path: path)

  defp go({:error, msg}, _path), do: {:error, msg}
  defp go({:ok, book}, path), do: Muro.Emit.Go.render(book, path, [])

  defp lean({:error, msg}, _path), do: {:error, msg}
  defp lean({:ok, book}, path), do: Muro.Emit.Lean.render(book, path, [])

  defp haskell({:error, msg}, _path), do: {:error, msg}
  defp haskell({:ok, book}, path), do: Muro.Emit.Haskell.render(book, path, [])

  defp node({:error, msg}, _stem), do: {:error, msg}
  defp node({:ok, book}, stem), do: Muro.Emit.Node.render(book, stem, :a)

  defp mbi({:error, msg}), do: {:error, msg}
  defp mbi({:ok, book}), do: Muro.Emit.Mbi.render(Muro.Prelude.for_emit(book))

  defp wgsl({:error, msg}, _stem), do: {:error, msg}
  defp wgsl({:ok, book}, stem), do: Muro.Emit.Wgsl.render(book, stem)

  defp exunit({:error, msg}, _path), do: {:error, msg}

  defp exunit({:ok, book}, path) do
    Muro.Emit.ExUnitSuite.render(path, Muro.Emit.exunit_module(path), Muro.Grade.erase_book(book))
  end

  defp attempt(fun) do
    try do
      norm(fun.())
    rescue
      e -> norm({:raise, e.__struct__, Exception.message(e)})
    catch
      kind, reason -> norm({:catch, kind, Exception.format(kind, reason, [])})
    end
  end

  defp norm(x) when is_binary(x) do
    cwd = File.cwd!()

    x
    |> String.replace(Path.expand(cwd), "")
    |> String.replace(cwd, "")
  end

  defp norm(x) when is_list(x), do: Enum.map(x, &norm/1)
  defp norm(x) when is_map(x), do: Map.new(x, fn {k, v} -> {norm(k), norm(v)} end)
  defp norm(x) when is_tuple(x), do: x |> Tuple.to_list() |> Enum.map(&norm/1) |> List.to_tuple()
  defp norm(x), do: x

  defp sha(bin), do: Base.encode16(:crypto.hash(:sha256, bin), case: :lower)

  # The OTP image moves between OTP 28 and OTP 29 on Elixir 1.20. The
  # file comment records the measurement.
  @parsed [:otp]

  @doc false
  def canon_picture(picture) when is_map(picture) do
    Map.new(picture, fn {backend, value} ->
      {backend, if(backend in @parsed, do: parsed(value), else: value)}
    end)
  end

  @doc false
  def parsed(x) when is_binary(x) do
    if String.starts_with?(String.trim_leading(x), "defmodule ") do
      case Code.string_to_quoted_with_comments(x, columns: false) do
        {:ok, ast, comments} -> {:elixir, strip(ast), Enum.map(comments, & &1.text)}
        _ -> x
      end
    else
      x
    end
  end

  def parsed(x) when is_list(x), do: Enum.map(x, &parsed/1)
  def parsed(x) when is_map(x), do: Map.new(x, fn {k, v} -> {parsed(k), parsed(v)} end)

  def parsed(x) when is_tuple(x),
    do: x |> Tuple.to_list() |> Enum.map(&parsed/1) |> List.to_tuple()

  def parsed(x), do: x

  # Drop parser metadata, and sort a map by its keys. Atom order in a VM
  # is not the order of the names, so the sort key is the external binary.
  defp strip({:%{}, meta, args}) when is_list(meta) do
    {base, pairs} =
      case args do
        [{:|, inner, [left, extra]}] when is_list(inner) and is_list(extra) ->
          {strip(left), extra}

        pairs when is_list(pairs) ->
          {nil, pairs}
      end

    pairs =
      pairs
      |> Enum.map(fn {k, v} -> {strip(k), strip(v)} end)
      |> Enum.sort_by(fn {k, _} -> :erlang.term_to_binary(k, [:deterministic]) end)

    if base, do: {:map, base, pairs}, else: {:map, pairs}
  end

  defp strip({form, meta, args}) when is_list(meta) and is_list(args) do
    {strip(form), Enum.map(args, &strip/1)}
  end

  defp strip({form, meta, ctx}) when is_list(meta) and is_atom(ctx) do
    {strip(form), ctx}
  end

  defp strip({a, b}), do: {strip(a), strip(b)}
  defp strip(list) when is_list(list), do: Enum.map(list, &strip/1)
  defp strip(other), do: other
end

if System.get_env("MURO_EMIT_DIGEST") == "1" do
  IO.puts(Enum.join(Muro.EmitExamples.lines(), "\n"))
end
