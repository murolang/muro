defmodule Muro.Refused do
  @moduledoc false

  # A requirement is a `temporal` declaration of the entry file.
  # Comparing formulas uses the parsed term, so comments, whitespace,
  # and line numbers are not part of the comparison. The checker is
  # asked for every declaration that fails. A name that is missing,
  # or a formula that differs, is reported before that check.

  @doc false
  def judge(path, names, opts \\ []) when is_binary(path) and is_list(names) and is_list(opts) do
    book_name = Keyword.get(opts, :book_name, path)
    label = Keyword.get(opts, :label, book_name)

    case File.read(path) do
      {:error, _} ->
        {:error, problem(label, "does not check\nmissing book #{book_name}")}

      {:ok, src} ->
        case Muro.Parser.parse(src) do
          {:error, msg} ->
            {:error, problem(label, "does not parse\n" <> prefix_locs(msg, book_name))}

          {:ok, book} ->
            judge_parsed(path, names, opts, requirements(book), book_name, label)
        end
    end
  end

  defp judge_parsed(path, names, opts, reqs, book_name, label) do
    case against_reqs(opts) do
      {:error, msg} ->
        {:error, join_problems(label, formula_problems(names, reqs, nil) ++ [msg])}

      against ->
        problems = formula_problems(names, reqs, against)

        if problems != [] do
          {:error, join_problems(label, problems)}
        else
          classify(path, names, opts, book_name, label)
        end
    end
  end

  defp against_reqs(opts) do
    case Keyword.get(opts, :against) do
      nil ->
        nil

      path ->
        name = Keyword.get(opts, :against_name, path)

        case File.read(path) do
          {:error, _} ->
            {:error, "#{name} is missing"}

          {:ok, src} ->
            case Muro.Parser.parse(src) do
              {:error, msg} ->
                {:error, "#{name} does not parse\n" <> prefix_locs(msg, name)}

              {:ok, book} ->
                {:ok, requirements(book), name}
            end
        end
    end
  end

  defp formula_problems(names, reqs, against) do
    Enum.flat_map(names, fn name ->
      entry = Map.get(reqs, name)
      missing = if entry == nil, do: ["#{name} is not a requirement"], else: []

      compared =
        case against do
          {:ok, other, against_name} ->
            case Map.get(other, name) do
              nil ->
                ["#{against_name} has no requirement #{name}"]

              formula when entry != nil and formula != entry ->
                ["#{name} differs from #{against_name}"]

              _formula ->
                []
            end

          _none ->
            []
        end

      missing ++ compared
    end)
  end

  defp classify(path, names, opts, book_name, label) do
    load = [fuel: Keyword.get(opts, :fuel, Muro.Check.default_fuel())]

    load =
      case Keyword.get(opts, :root) do
        root when is_binary(root) -> Keyword.put(load, :root, root)
        _other -> load
      end

    case Muro.Load.diagnose(path, load) do
      :ok ->
        {:error, problem(label, "the book checks")}

      {:error, msg} ->
        {:error, problem(label, "does not check\n" <> msg)}

      {:failures, items} ->
        case refusal_problems(names, items) do
          [] -> {:ok, expected_line(book_name, names)}
          problems -> {:error, join_problems(label, problems)}
        end
    end
  end

  defp refusal_problems(names, items) do
    named = MapSet.new(names)

    failed =
      MapSet.new(for %{name: name} <- items, is_binary(name), do: name)

    held =
      for name <- names, not MapSet.member?(failed, name) do
        "#{name} did not fail"
      end

    extras =
      for %{name: name, message: msg} <- items,
          not (is_binary(name) and MapSet.member?(named, name)) do
        head = if is_binary(name), do: "#{name} also fails", else: "also fails"
        head <> "\n" <> msg
      end

    held ++ extras
  end

  defp requirements(book) do
    Enum.reduce(book, %{}, fn
      %{kind: :temporal, name: name, formula: formula}, acc when is_binary(name) ->
        Map.put(acc, name, formula)

      _, acc ->
        acc
    end)
  end

  defp expected_line(book_name, names) do
    "refused as expected: #{book_name} (#{Enum.join(names, ", ")})"
  end

  defp problem(label, text), do: "#{label}: #{text}"

  defp join_problems(label, problems) do
    Enum.map_join(problems, "\n", &problem(label, &1))
  end

  defp prefix_locs(msg, name) do
    Regex.replace(~r/^(\d+:\d+:)/m, msg, "#{name}:\\1")
  end
end
