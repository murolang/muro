defmodule Muro.CLI.Check do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Check.default_fuel()),
        doc:
          "How far the checker reduces, for each definition. When several files are named, this same N is the bound for every file. Running out is reported as out of fuel. That is not acceptance and it is not a type error. Raise N and check again. A cannot convert failure is definite at every fuel."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro check type-checks one or more .muro files, or the built-in book when no path is given. It reads each file and the prelude. It writes nothing. On success it prints the version, then one line per keyed family and one line per temporal declaration that holds, in book order, then one line per projected pair of each choreography, then one line per definition the entry file reaches that depends on an axiom and is not a run, then "All terms check. Design rule: evidence never becomes a run." A family marked may redeliver names that mark on its line. A family marked may revert names that mark after it. The printed order is fixed. A formula that says relies and a closed-list entry (idempotent init, in order, or dense), and holds, prints a following line naming that contract. may redeliver and may revert are not that line. The entry file reaches every definition it declares, and every definition mentioned from one it reaches. An imported definition that chain does not mention is not printed. Several axioms on one line are separated by a comma and a space, in the order the axioms are declared. A spec or evidence definition that is reached is printed and the check still succeeds. A book with no keyed family, no temporal declaration, no choreography, and no reached definition that depends on an axiom prints the success sentence immediately after the version. A book that imports packages then prints one "conforms to" line per package. A refusal of one file prints the version on standard output and every failing definition on standard error, in book order. A run that depends on an axiom is refused, including a run in an imported book, and it is not emitted. out of fuel means the checker stopped reducing. It is not acceptance. Copy syntax from the examples rather than writing it from memory.

      Several paths are checked at the same time, no more books at once than the machine has schedulers, and the results are printed in the order given. Each result is the report that path would print alone, under a header line that is "# " and the path as given. One path, and no path, print that report with no header. Every result of a multi-file check is printed on standard output, including every refusal, and standard error stays empty. The exit code is 1 when any book is refused. --fuel is the bound for every file. The self-contained executable runs this check and skips Mix startup. mix muro.check is the same check inside Mix.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre(["muro check [path.muro ...] [--fuel N]"])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"path.muro",
           "Optional, and repeatable. One path checks that book and prints no header. Several paths check those books and print each result under a header, in the order given. When every path is omitted, the built-in book is checked."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "IMPORTS",
        Muro.CLI.Text.prose("""
        import "std:file.muro" loads a book of the ordinary library compiled into this executable. The same bytes are used from a Hex install, from this binary, and from a checkout. A name that is not one of those books is an error, and the message lists them. A path with .., or any path that leaves the library, is refused. import "pkg:name/file.muro" loads a package file. A relative path is relative to the importing file. A file reached twice joins once.
        """)
      ),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples(
          [
            {"muro check", "Check the built-in book."},
            {"muro check examples/half_ok.muro", "Check one file. The output has no header."},
            {"muro check examples/half_ok.muro examples/nats.muro examples/meet.muro",
             "Check three files. The results stay in this order."},
            {"muro check examples/half_ok.muro --fuel 4000", "Give that file a larger bound."},
            {"muro check examples/half_ok.muro examples/nats.muro --fuel 4000",
             "The same bound applies to both files."}
          ],
          "\n\n"
        )
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0", "Every named book checks. With no path, the built-in book checks."},
          {"1", "A book does not check, --fuel is not a positive integer, or a flag is unknown."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/start",
          "https://muro-lang.dev/docs/language",
          "https://muro-lang.dev/docs/library",
          "https://muro-lang.dev/docs/packages",
          "https://muro-lang.dev/docs/grammar",
          "https://muro-lang.dev/docs/binary"
        ])
      )
    ])
  end

  @doc false
  def run(args) do
    version = "Muro v#{Mix.Tasks.Muro.version()}\n"
    {opts, paths, invalid} = OptionParser.parse(args, strict: switches())

    cond do
      invalid != [] ->
        {:raise, version, "unknown option: #{inspect(invalid)}"}

      Keyword.get(opts, :fuel, Muro.Check.default_fuel()) <= 0 ->
        {:raise, version, "--fuel must be a positive integer"}

      true ->
        fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
        check(paths, fuel, version)
    end
  end

  # A test records the start and the end of one book's check. Production
  # leaves this unset. The dictionary that holds the success lines is
  # per process, so the hook runs on the process that checks that book.
  @doc false
  def pace(fun) when is_function(fun, 2) do
    :persistent_term.put({__MODULE__, :pace}, fun)
    :ok
  end

  def pace(nil) do
    :persistent_term.erase({__MODULE__, :pace})
    :ok
  end

  defp check([], fuel, version) do
    finish(Muro.Check.check_sig(Muro.Example.book(), fuel: fuel), version)
  end

  defp check([path], fuel, version) do
    finish(Muro.conforms(path, fuel: fuel), version)
  end

  # Each book runs on its own process, because the success lines are
  # stored in the process dictionary of the process that checks it.
  # `ordered: true` yields argument order after the books finish.
  # Fuel is the only bound, so the task timeout is infinity. The
  # concurrency is the number of schedulers online.
  defp check(paths, fuel, version) when is_list(paths) do
    sections =
      paths
      |> Task.async_stream(
        fn path -> section(path, fuel, version) end,
        ordered: true,
        max_concurrency: System.schedulers_online(),
        timeout: :infinity
      )
      |> Enum.zip(paths)
      |> Enum.map(fn
        {{:ok, section}, _path} ->
          section

        {{:exit, reason}, path} ->
          %{
            path: path,
            refused: true,
            body: version <> Muro.CLI.ensure_nl("#{path}: check failed: #{inspect(reason)}")
          }
      end)

    text =
      Enum.map_join(sections, "\n", fn %{path: path, body: body} ->
        "# " <> path <> "\n" <> Muro.CLI.ensure_nl(String.trim_trailing(body, "\n"))
      end)

    if Enum.any?(sections, & &1.refused) do
      {:exit, 1, text, []}
    else
      {:ok, text, ""}
    end
  end

  defp section(path, fuel, version) do
    pace(path, :start)

    try do
      {refused, body} =
        try do
          case finish(Muro.conforms(path, fuel: fuel), version) do
            {:ok, stdout, stderr} ->
              {false, stdout <> stderr}

            {:raise, stdout, message} ->
              {true, stdout <> Muro.CLI.ensure_nl(message)}
          end
        catch
          kind, reason ->
            {true,
             version <>
               Muro.CLI.ensure_nl("#{path}: check failed (#{kind}): #{inspect(reason)}")}
        end

      %{path: path, refused: refused, body: body}
    after
      pace(path, :done)
    end
  end

  defp pace(path, phase) do
    case :persistent_term.get({__MODULE__, :pace}, nil) do
      fun when is_function(fun, 2) -> fun.(path, phase)
      _ -> :ok
    end
  end

  defp finish(:ok, version) do
    {:ok, version <> temporal() <> choreo() <> axioms() <> success(), ""}
  end

  defp finish({:ok, lines}, version) do
    {:ok,
     version <> temporal() <> choreo() <> axioms() <> success() <> Muro.CLI.join_lines(lines), ""}
  end

  defp finish({:error, message}, version) do
    {:raise, version, message}
  end

  defp success, do: "All terms check. Design rule: evidence never becomes a run.\n"

  # Muro.Temporal lines, in book order. Empty when the book has none.
  defp temporal do
    Muro.Check.temporal_lines()
    |> Enum.map(&(&1 <> "\n"))
    |> Enum.join()
  end

  # One line per projected pair. Empty when the book has no choreography.
  defp choreo do
    Muro.Check.choreo_lines()
    |> Enum.map(&(&1 <> "\n"))
    |> Enum.join()
  end

  # One line per definition that reaches an axiom. Empty when none do.
  defp axioms do
    Muro.Check.axiom_lines()
    |> Enum.map(&(&1 <> "\n"))
    |> Enum.join()
  end
end
