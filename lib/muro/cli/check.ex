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
      },
      %{
        name: :max_states,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Family.Graph.default_max_states()),
        doc:
          "The most reachable states one keyed family's search keeps in memory. Past N each temporal declaration over that family whose search hits the bound fails with more than N reachable states. A formula whose own search hits the bound does not fail the family declaration. That is not acceptance. Every held for every key obligation is discharged by Muro.Family.Unified.once-every-obligation without a search, under either --family-search, so --max-states bounds only the formulas that still search. Split the family or raise N and check again."
      },
      %{
        name: :family_search,
        type: :string,
        value: "full|cone",
        default: "cone",
        doc:
          "How a keyed family's always formulas are decided. cone (the default) decides each always formula that no hold-rule lemma discharges on a smaller model that keeps only the kinds and once steps it reads. Its line says holds in N reachable states of its smaller model. A formula that does not hold there, or that cone does not reduce, is decided on the full search, which is still bounded by --max-states, and that verdict is printed. Once a formula falls back to the full search and that search fits under --max-states, the family's later formulas are decided on it too, without a smaller model. full builds one search of the fixed script and decides every non-lemma formula on it. Every held for every key obligation is discharged by Muro.Family.Unified.once-every-obligation without a search. eventually and leads_to always use the full search."
      },
      %{
        name: :expect_refused,
        type: :keep,
        value: "NAME",
        default: "none",
        doc:
          "Name a requirement that must fail. Repeat the flag for each requirement. The book must parse. Every declaration other than those names must check. Each named requirement must fail. Success prints one line, refused as expected: <path> (<names>), and does not print All terms check. The book checks, a parse error, another declaration failing, a name that is not a requirement, or a named requirement that holds, is an error. One book."
      },
      %{
        name: :against,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "A book whose formula for each --expect-refused name must be the same, after parsing. Comments, whitespace, and line numbers are not part of that comparison. A missing requirement, or a formula that differs, is an error. The book is not type-checked. Needs --expect-refused."
      },
      %{
        name: :json,
        type: :boolean,
        default: "false",
        doc:
          "Write one JSON document on standard output and leave standard error empty. The schema is muro.check/v1. Each file has a path, a status, docs, and the muro version. Each declaration has a status proved, failed, or unknown, and the source range the parser recorded. A definition may include doc, equation, and refutes. A hole is unknown. An axiom is unknown. Out of fuel is unknown. Exit codes are unchanged. This does not combine with --expect-refused or --against. --fuel does apply."
      },
      %{
        name: :certificate,
        type: :boolean,
        default: "false",
        doc:
          "Verify a Core Erlang sidecar certificate against its source book and emitted .core file. Expects three paths: <book.muro> <target.core> <target.core.cert.muro>. Checks SHA-256 provenance headers, re-elaborates the book to Muro.IR, re-parses the .core module to CMod, checks exact structural agreement with cert_data, cert_ir, cert_ce, and each FunCorrect theorem statement, forbids axioms and holes, and type-checks the certificate in Muro. Does not combine with --json, --expect-refused, or --against. --fuel applies."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro check type-checks one or more .muro files, or the built-in book when no path is given. It reads each file and the prelude. It writes nothing. On success it prints the version, then one line per keyed family and one line per temporal declaration that holds, in book order, then one line per projected pair of each choreography, then one line per definition the entry file reaches that depends on an axiom and is not a run, then "All terms check. Design rule: evidence never becomes a run." A family marked may redeliver names that mark on its line. A family marked may revert names that mark after it. The printed order is fixed. A formula that says relies and a closed-list entry (idempotent init, in order, or dense), and holds, prints a following line naming that contract. may redeliver and may revert are not that line. The entry file reaches every definition it declares, and every definition mentioned from one it reaches. An imported definition that chain does not mention is not printed. Several axioms on one line are separated by a comma and a space, in the order the axioms are declared. A spec or evidence definition that is reached is printed and the check still succeeds. A book with no keyed family, no temporal declaration, no choreography, and no reached definition that depends on an axiom prints the success sentence immediately after the version. A book that imports packages then prints one "conforms to" line per package. A refusal of one file prints the version on standard output and every failing definition on standard error, in book order. A run that depends on an axiom is refused, including a run in an imported book, and it is not emitted. out of fuel means the checker stopped reducing. It is not acceptance. Copy syntax from the examples rather than writing it from memory.

      Several paths are checked at the same time, no more books at once than the machine has schedulers, and the results are printed in the order given. Each result is the report that path would print alone, under a header line that is "# " and the path as given. One path, and no path, print that report with no header. Every result of a multi-file check is printed on standard output, including every refusal, and standard error stays empty. The exit code is 1 when any book is refused. --fuel is the bound for every file. The self-contained executable runs this check and skips Mix startup. mix muro.check is the same check inside Mix.

      --expect-refused NAME checks one book that must be refused. Repeat the flag for each requirement. The book must parse, every other declaration must check, and each named requirement must fail. Success prints the version and one line, refused as expected: <path> (<names>). It does not print All terms check. --against PATH parses that book and requires each named requirement to be the same formula in both. Comments, whitespace, and line numbers are ignored. Any other outcome is an error, and the exit code is 1.

      --json writes that same check as one JSON document on standard output. Standard error stays empty, including when a book is refused. The version is a field of the document. The schema is muro.check/v1. Exit codes are the same as without --json. A book the checker accepts can still have status unknown, when a declaration is an axiom or depends on one. A book the checker refuses can have status failed or unknown. A hole and out of fuel are unknown. --fuel applies. --json does not combine with --expect-refused or --against, and that misuse prints the same usage error as any other refused flag.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro check [path.muro ...] [--fuel N] [--json]",
          "muro check --expect-refused NAME [--against PATH] path.muro",
          "muro check --certificate book.muro target.core target.core.cert.muro"
        ])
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
            {"muro check examples/half_ok.muro --json",
             "Write one JSON document. The schema is muro.check/v1."},
            {"muro check examples/half_ok.muro --fuel 4000", "Give that file a larger bound."},
            {"muro check examples/half_ok.muro examples/nats.muro --fuel 4000",
             "The same bound applies to both files."},
            {"muro check --expect-refused NAME bad.muro",
             "Exit 0 when NAME fails and the rest of that book checks."},
            {"muro check --expect-refused NAME --against main.muro bad.muro",
             "Also require that formula to match main.muro."}
          ],
          "\n\n"
        )
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "Every named book checks. With no path, the built-in book checks. With --expect-refused, the named requirements fail and the rest of that one book checks."},
          {"1",
           "A book does not check, --expect-refused does not get that refusal, --fuel or --max-states is not a positive integer, --family-search is not full or cone, or a flag is unknown."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/start",
          "https://muro-lang.dev/docs/check-json",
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
    names = Keyword.get_values(opts, :expect_refused)
    against = Keyword.get(opts, :against)
    search = opts[:family_search]
    json? = Keyword.get(opts, :json, false)
    cert? = Keyword.get(opts, :certificate, false)
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    cond do
      invalid != [] ->
        {:raise, version, "unknown option: #{inspect(invalid)}"}

      fuel <= 0 ->
        {:raise, version, "--fuel must be a positive integer"}

      Keyword.get(opts, :max_states, 1) <= 0 ->
        {:raise, version, "--max-states must be a positive integer"}

      search not in [nil, "full", "cone"] ->
        {:raise, version, "--family-search must be full or cone"}

      cert? and (json? or names != [] or against != nil) ->
        {:raise, version,
         "--certificate does not combine with --json, --expect-refused, or --against"}

      cert? and length(paths) != 3 ->
        {:raise, version,
         "--certificate expects <book.muro> <target.core> <target.core.cert.muro>"}

      cert? ->
        [book_path, core_path, cert_path] = paths
        check_certificate(book_path, core_path, cert_path, fuel, version)

      json? and (names != [] or against != nil) ->
        {:raise, version, "--json does not combine with --expect-refused or --against"}

      names == [] and against != nil ->
        {:raise, version, "--against needs --expect-refused"}

      names == [] and json? ->
        with_family_search(opts, fn ->
          check_json(paths, fuel, version)
        end)

      names == [] ->
        with_family_search(opts, fn ->
          check(paths, fuel, version)
        end)

      Enum.any?(names, &(&1 == "")) ->
        {:raise, version, "--expect-refused needs a name"}

      paths == [] ->
        {:raise, version, "--expect-refused needs a book"}

      length(paths) != 1 ->
        {:raise, version, "--expect-refused checks one book"}

      name = repeated_name(names) ->
        {:raise, version, "--expect-refused repeats #{name}"}

      true ->
        with_family_search(opts, fn ->
          expect_refused(hd(paths), names, against, opts, version)
        end)
    end
  end

  # The family search reads application values, so that every book of a
  # multi-file check sees them. A flag sets its value for this run only.
  # An absent flag keeps whatever the host configured, and the previous
  # values come back when the run ends, so one run in a VM does not carry
  # its flags into later work.
  defp with_family_search(opts, run) do
    flags = [
      family_max_states: opts[:max_states],
      family_search: opts[:family_search] && String.to_existing_atom(opts[:family_search])
    ]

    saved = for {key, _} <- flags, do: {key, Application.fetch_env(:muro, key)}
    for {key, value} <- flags, value != nil, do: Application.put_env(:muro, key, value)

    try do
      run.()
    after
      Enum.each(saved, &restore_env/1)
    end
  end

  defp restore_env({key, {:ok, value}}), do: Application.put_env(:muro, key, value)
  defp restore_env({key, :error}), do: Application.delete_env(:muro, key)

  defp repeated_name(names) do
    names
    |> Enum.frequencies()
    |> Enum.find_value(fn {name, count} -> if count > 1, do: name end)
  end

  defp expect_refused(path, names, against, opts, version) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())

    result =
      Muro.Refused.judge(Path.expand(path), names,
        fuel: fuel,
        root: Muro.Manifest.root(),
        against: if(against, do: Path.expand(against)),
        against_name: against,
        book_name: path,
        label: path
      )

    case result do
      {:ok, line} -> {:ok, version <> line <> "\n", ""}
      {:error, message} -> {:raise, version, message}
    end
  end

  defp check_certificate(book_path, core_path, cert_path, fuel, version) do
    case Muro.verify_certificate(book_path, core_path, cert_path, fuel: fuel) do
      {:ok, summary} ->
        cov_lines =
          Enum.map_join(summary.coverage, fn c ->
            "coverage: " <> Muro.Emit.Core.Scope.format_coverage_entry(c) <> "\n"
          end)

        cert_line =
          "certificate verified: #{cert_path} (#{summary.validated} validated, #{summary.validated_conditional} validated_conditional, #{summary.tested_only} tested_only)\n"

        {:ok, version <> cov_lines <> cert_line <> success(), ""}

      {:error, message} ->
        {:raise, version, message}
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

  defp check_json([], fuel, version) do
    finish_json([builtin_survey(fuel)], version_of(version))
  end

  defp check_json([path], fuel, version) do
    finish_json([json_section(path, fuel)], version_of(version))
  end

  defp check_json(paths, fuel, version) when is_list(paths) do
    surveys =
      paths
      |> Task.async_stream(
        fn path -> json_section(path, fuel) end,
        ordered: true,
        max_concurrency: System.schedulers_online(),
        timeout: :infinity
      )
      |> Enum.zip(paths)
      |> Enum.map(fn
        {{:ok, survey}, _path} ->
          survey

        {{:exit, reason}, path} ->
          %{crash_survey(path, nil, reason) | error: "#{path}: check failed: #{inspect(reason)}"}
      end)

    finish_json(surveys, version_of(version))
  end

  defp json_section(path, fuel) do
    pace(path, :start)

    try do
      case Muro.Load.survey(path, fuel: fuel, label: path) do
        {:ok, survey} -> survey
      end
    catch
      kind, reason -> crash_survey(path, kind, reason)
    after
      pace(path, :done)
    end
  end

  defp builtin_survey(fuel) do
    Muro.Check.begin_meeting_graphs()

    try do
      base = %{
        given: nil,
        path: nil,
        display: nil,
        src: nil,
        decls: Muro.Example.book(),
        outcome: :refused,
        checked: false,
        error: nil,
        failures: [],
        axioms: []
      }

      case Muro.Check.failure_report(Muro.Example.book(), fuel: fuel) do
        :ok ->
          %{base | outcome: :accepted, checked: true, axioms: Muro.Check.axiom_lines()}

        {:error, msg} ->
          %{base | error: msg}

        {:failures, items} ->
          %{base | checked: true, failures: items, axioms: Muro.Check.kept_axiom_lines()}
      end
    after
      _ = Muro.Check.take_meeting_graphs()
    end
  end

  defp crash_survey(path, nil, reason) do
    crash_survey(path, "exit", reason)
  end

  defp crash_survey(path, kind, reason) do
    %{
      given: path,
      path: path,
      display: path,
      src: nil,
      decls: [],
      outcome: :refused,
      checked: false,
      error: "#{path}: check failed (#{kind}): #{inspect(reason)}",
      failures: [],
      axioms: []
    }
  end

  defp finish_json(surveys, version) do
    text = surveys |> Muro.Check.Report.document(version) |> Muro.Check.Report.encode()

    if Enum.any?(surveys, &(&1.outcome != :accepted)) do
      {:exit, 1, text, []}
    else
      {:ok, text, ""}
    end
  end

  defp version_of("Muro v" <> rest), do: String.trim_trailing(rest, "\n")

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
