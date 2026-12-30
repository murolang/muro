defmodule Muro.CLI.Trace do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :live,
        type: :boolean,
        default: "false",
        doc:
          "Read NDJSON events from standard input one line at a time, print each decision immediately, and flush before waiting for the next line. Refusals and malformed lines leave state unchanged and exit 1 at EOF."
      },
      %{
        name: :load_state,
        type: :string,
        value: "FILE",
        default: "none",
        doc:
          "Restore and validate a saved muro.trace.state/v1 JSON state file before checking. Works with batch checking and --live."
      },
      %{
        name: :save_state,
        type: :string,
        value: "FILE",
        default: "none",
        doc:
          "Save the valid checker state as muro.trace.state/v1 JSON to FILE when checking finishes. Works with batch checking and --live."
      },
      %{
        name: :generate,
        type: :boolean,
        default: "false",
        doc:
          "Write valid traces for the protocol instead of checking a recorded trace. The same book and the same bounds write the same text."
      },
      %{
        name: :protocol,
        type: :string,
        value: "NAME",
        default: "the only session or choreography in the book",
        doc:
          "The session or choreography to step. Required when the book has more than one. The error lists the candidates."
      },
      %{
        name: :complete,
        type: :boolean,
        default: "false",
        doc:
          "Require every instance to reach end. A prefix that stops early, and an affine stop, are reported and the command exits 1. This flag does not apply to --generate."
      },
      %{
        name: :require_all_actions,
        type: :boolean,
        default: "false",
        doc:
          "Exit 1 when a static action of the protocol was not observed. Coverage is the actions written in the protocol, counted once through a recursion. This flag does not apply to --generate."
      },
      %{
        name: :require_all_branches,
        type: :boolean,
        default: "false",
        doc:
          "Exit 1 when a branch of choose, branch, a bit on, a case, or a choreography chooses was not observed. This flag does not apply to --generate."
      },
      %{
        name: :json,
        type: :boolean,
        default: "false",
        doc:
          "Print JSON on standard output and keep standard error empty for stepped results. In --live mode, print one JSON line per event plus a final summary line. Does not apply to --generate."
      },
      %{
        name: :limit,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Trace.default_limit()),
        doc:
          "With --generate, the maximum number of traces. The search stops after this many traces. It does not apply to a check."
      },
      %{
        name: :max_steps,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Trace.default_max_steps()),
        doc:
          "With --generate, the maximum number of events in one trace. A recursive protocol stops within this bound. It does not apply to a check."
      },
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Check.default_fuel()),
        doc: "The checker's fuel for the book. out of fuel is not acceptance."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro trace checks a recorded NDJSON trace or a live NDJSON stream against one session or one choreography, and muro trace --generate writes valid traces of that protocol. A session decides conformance through protocol derivatives (Muro.Deriv). A choreography steps Muro.Choreo.advance/2 in the written order. Each JSON object is one event. A blank line is skipped. A line whose first non-space character is # is a comment. Instances are distinguished by id. An omitted id is the empty string. Each id is checked on its own.
      """),
      Muro.CLI.Text.prose("""
      A conforming prefix exits 0. --complete also requires every instance to be at end. --live reads standard input line by line, reports each event and the remaining protocol immediately, and flushes before waiting for the next line. --save-state and --load-state persist and validate state between runs using the muro.trace.state/v1 JSON format. A refusal leaves checker state unchanged.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro trace SPEC.muro TRACE.ndjson [--protocol NAME]",
          "muro trace SPEC.muro --live [--protocol NAME]",
          "muro trace --generate SPEC.muro [--protocol NAME]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"SPEC.muro", "Required. The book that declares the session or choreography."},
          {"TRACE.ndjson",
           "Required unless --generate or --live is set. One event per line. Pass - to read standard input in batch mode."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro trace book.muro trace.ndjson", "Check a recorded trace."},
          {"muro trace book.muro --live", "Check incoming NDJSON messages on stdin."},
          {"muro trace --generate book.muro", "Write valid traces of the one protocol."},
          {"muro trace book.muro", "Exits 1. A check needs a book and a trace, or --live."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "Every event conformed, and every coverage or --complete check passed. --generate wrote the traces."},
          {"1",
           "A violation, a coverage miss, an unfinished instance under --complete, a malformed line, invalid state, a book that does not check, an unknown protocol, or a flag that does not apply."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre(["https://muro-lang.dev/docs/trace"])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, paths, invalid} = OptionParser.parse(args, strict: switches())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      not positive?(opts, :limit, Muro.Trace.default_limit()) ->
        {:raise, "", "--limit must be a positive integer"}

      not positive?(opts, :max_steps, Muro.Trace.default_max_steps()) ->
        {:raise, "", "--max-steps must be a positive integer"}

      not positive?(opts, :fuel, Muro.Check.default_fuel()) ->
        {:raise, "", "--fuel must be a positive integer"}

      opts[:generate] ->
        generate(paths, opts)

      opts[:live] ->
        live(paths, opts)

      true ->
        check(paths, opts)
    end
  end

  defp positive?(opts, key, default) do
    n = Keyword.get(opts, key, default)
    is_integer(n) and n >= 1
  end

  defp generate(paths, opts) do
    cond do
      length(paths) != 1 ->
        {:raise, "", "expected one book"}

      opts[:live] ->
        {:raise, "", "--live does not apply to --generate"}

      Keyword.has_key?(opts, :load_state) ->
        {:raise, "", "--load-state does not apply to --generate"}

      Keyword.has_key?(opts, :save_state) ->
        {:raise, "", "--save-state does not apply to --generate"}

      opts[:json] ->
        {:raise, "", "--json does not apply to --generate"}

      opts[:complete] ->
        {:raise, "", "--complete does not apply to --generate"}

      opts[:require_all_actions] ->
        {:raise, "", "--require-all-actions does not apply to --generate"}

      opts[:require_all_branches] ->
        {:raise, "", "--require-all-branches does not apply to --generate"}

      true ->
        case Muro.Trace.generate(hd(paths), gen_opts(opts)) do
          {:ok, text} -> {:ok, text, ""}
          {:error, msg} -> {:raise, "", msg}
        end
    end
  end

  defp live(paths, opts) do
    cond do
      Keyword.has_key?(opts, :limit) ->
        {:raise, "", "--limit does not apply without --generate"}

      Keyword.has_key?(opts, :max_steps) ->
        {:raise, "", "--max-steps does not apply without --generate"}

      paths == [] ->
        {:raise, "", "expected one book"}

      length(paths) == 2 and Enum.at(paths, 1) != "-" ->
        {:raise, "", "--live reads standard input; do not pass a trace file"}

      length(paths) > 2 ->
        {:raise, "", "expected one book"}

      true ->
        case Muro.Trace.live(hd(paths), live_opts(opts)) do
          {:ok, _report} -> {:ok, "", ""}
          {:error, report} when is_map(report) -> {:exit, 1, "", []}
          {:error, msg} when is_binary(msg) -> {:raise, "", msg}
        end
    end
  end

  defp check(paths, opts) do
    cond do
      length(paths) != 2 ->
        {:raise, "", "expected a book and a trace"}

      Keyword.has_key?(opts, :limit) ->
        {:raise, "", "--limit does not apply without --generate"}

      Keyword.has_key?(opts, :max_steps) ->
        {:raise, "", "--max-steps does not apply without --generate"}

      true ->
        present(Muro.Trace.check(hd(paths), Enum.at(paths, 1), check_opts(opts)), opts[:json])
    end
  end

  defp present({:ok, report}, true), do: {:ok, report.json, ""}
  defp present({:ok, report}, _), do: {:ok, report.text, ""}

  defp present({:error, report}, true) when is_map(report) do
    {:exit, 1, report.json, []}
  end

  defp present({:error, report}, _) when is_map(report) do
    {:exit, 1, report.text, String.split(report.stderr, "\n", trim: true)}
  end

  defp present({:error, msg}, _) when is_binary(msg), do: {:raise, "", msg}

  defp gen_opts(opts) do
    [
      protocol: opts[:protocol],
      fuel: Keyword.get(opts, :fuel, Muro.Check.default_fuel()),
      limit: Keyword.get(opts, :limit, Muro.Trace.default_limit()),
      max_steps: Keyword.get(opts, :max_steps, Muro.Trace.default_max_steps())
    ]
  end

  defp check_opts(opts) do
    [
      protocol: opts[:protocol],
      fuel: Keyword.get(opts, :fuel, Muro.Check.default_fuel()),
      complete: opts[:complete] || false,
      require_all_actions: opts[:require_all_actions] || false,
      require_all_branches: opts[:require_all_branches] || false,
      load_state: opts[:load_state],
      save_state: opts[:save_state]
    ]
  end

  defp live_opts(opts) do
    Keyword.put(check_opts(opts), :json, opts[:json] || false)
  end
end
