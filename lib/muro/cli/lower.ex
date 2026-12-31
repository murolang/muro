defmodule Muro.CLI.Lower do
  @moduledoc false

  alias Muro.Beam
  alias Muro.Beam.{Explorer, Reduction}

  @beam_only_opts [:spec, :to, :check, :print_muro, :fuel, :max_states, :reduction]
  @rust_only_opts [:laws]

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def aliases, do: [o: :out]

  @doc false
  def options do
    [
      %{
        name: :from,
        type: :string,
        value: "LANG",
        default: "none (required)",
        doc:
          "Source front to lower from (#{Enum.join(Muro.Lower.frontends(), ", ")}). Missing or unsupported values are refused."
      },
      %{
        name: :out,
        short: "o",
        type: :string,
        value: "PATH",
        default: "standard output",
        doc:
          "Write the lowered Muro book to PATH instead of standard output (both --from rust and --from beam). Nothing is written when lowering is refused. Does not combine with --check."
      },
      %{
        name: :laws,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "For --from rust: append Muro evidence definitions from PATH to the lowered book so muro check checks the lowered code and its laws together."
      },
      %{
        name: :spec,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "For --from beam: client-behaviour spec file. Required in check mode. Optional when writing the lowered book with --print-muro to select one module among several .beam files."
      },
      %{
        name: :to,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "For --from beam: target .beam file for an OTP hot-upgrade check (v1 -> v2 via code_change/3). Does not combine with --print-muro or -o/--out."
      },
      %{
        name: :check,
        type: :boolean,
        default: "true for --from beam when --spec is given without --print-muro",
        doc:
          "For --from beam: lower the input, type-check the lowered Muro book, and run the bounded OTP interleaving explorer against --spec."
      },
      %{
        name: :print_muro,
        type: :boolean,
        default: "false",
        doc:
          "For --from beam: lower and type-check the input, then write the lowered .muro book to standard output (or -o PATH). Does not combine with --check or --to."
      },
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Beam.default_fuel()),
        doc:
          "For --from beam: fuel bound for type-checking the lowered book and normalizing each callback transition. out of fuel is not acceptance."
      },
      %{
        name: :max_states,
        type: :integer,
        value: "N",
        default: Integer.to_string(Beam.default_max_states()),
        doc:
          "For --from beam: maximum reachable states explored in check mode. Exceeding N exits 1 and is not acceptance."
      },
      %{
        name: :reduction,
        type: :string,
        value: "auto|symmetry|por|none",
        default: "auto",
        doc:
          "For --from beam: state-space reduction in check mode. auto (default) enables sound client symmetry reduction and sound partial-order reduction where applicable, falling back to full exploration whenever client identity may be observable. none runs the full unreduced search for comparison."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro lower lowers supported source or compiled artifacts into a Muro book through one --from interface. Both fronts share --from, lowered-book output (standard output or -o/--out PATH), and refusal reporting (exit 1, refusal message on standard error, empty standard output, and -o never created or overwritten).
      """),
      Muro.CLI.Text.prose("""
      With --from rust it translates a pure Rust source module into a Muro book so laws stated about the lowered definitions can be checked by muro check and optionally emitted back as host tests. Integer arithmetic uses explicit wrapping or checked methods (wrapping_add, wrapping_sub, wrapping_mul, wrapping_neg, checked_add, checked_sub, checked_mul, checked_div, checked_rem); bare +, -, *, /, %, shifts, and as casts are refused so debug and release semantics cannot diverge. Anything outside the subset is refused with a line:col message naming the construct.
      """),
      Muro.CLI.Text.prose("""
      With --from beam it reads compiled .beam files as Core Erlang through the core_v1 debug_info backend (covering Erlang gen_server and Elixir GenServer modules), refuses any construct outside the supported subset with module, function/arity, and file:line, type-checks the lowered Muro book, and either writes the lowered Muro (--print-muro or -o PATH) or checks every interleaving of --spec (including unbounded {:repeat, ...} and {:loop, ...} client turns, and optional --to hot upgrade via code_change/3) under OTP per-sender FIFO semantics within --max-states and --fuel. The check covers arbitrary-precision integers, handle_info/2, terminate/2, send_after timers, callback timeouts, several named servers (including call cycles reported as deadlock), caller PIDs from handle_call/3 From, monitors and :DOWN delivery, links, trap_exit, explicit exit/1 and exit/2, client exits and crashes, and opt-in server crash propagation. Effects and process primitives are data returned by the callback and applied by the explorer. Sound client symmetry reduction and partial-order reduction are enabled by default (--reduction auto) and fall back to full exploration whenever client identity may be observable; pass --reduction none for the full unreduced search. The explorer is finite model checking in Elixir over the lowered terms for the stated client scripts and bounds; hitting --max-states or --fuel is never acceptance, and the lowering itself is not formally proved.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]",
          "muro lower --from beam FILE.beam ... --spec SPEC.exs [--check]",
          "    [--fuel N] [--max-states N] [--reduction auto|symmetry|por|none]",
          "muro lower --from beam V1.beam --to V2.beam --spec SPEC.exs",
          "muro lower --from beam FILE.beam ... --print-muro [--spec SPEC.exs]",
          "    [--fuel N] [-o OUT.muro]",
          "muro lower --from beam FILE.beam ... -o OUT.muro [--fuel N]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"FILE.rs",
           "Required for --from rust. One source file in the language named by --from."},
          {"FILE.beam ...",
           "Required for --from beam. One or more compiled .beam files containing debug_info."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro lower --from rust module.rs",
           "Lower module.rs and print the Muro book on standard output."},
          {"muro lower --from rust module.rs -o module.muro",
           "Write the lowered Muro book to module.muro."},
          {"muro lower --from beam server.beam --spec spec.exs",
           "Lower server.beam, check the lowered Muro, and explore spec.exs."},
          {"muro lower --from beam v1/server.beam --to v2/server.beam --spec spec.exs",
           "Check client interleavings and quiescent code_change/3 upgrade from v1 to v2."},
          {"muro lower --from beam server.beam --print-muro",
           "Lower server.beam and print the checked .muro book on stdout."},
          {"muro lower --from beam server.beam -o server.muro",
           "Lower server.beam and write the checked .muro book to server.muro."},
          {"muro lower --from beam server.beam",
           "Exits 1. Pass --spec PATH to check, or --print-muro or -o PATH to write the lowered book."},
          {"muro lower --from python module.rs",
           "Exits 1. Unsupported --from language is refused."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "Lowering succeeded and the lowered book was written to stdout or -o, or (for --from beam in check mode) every explored interleaving satisfied the spec."},
          {"1",
           "Missing or unsupported --from, invalid or front-mismatched option, unreadable input/laws/spec file, unwritable -o path, out-of-subset construct refusal, or (for --from beam in check mode) a property violation, --max-states exceeded, or out of fuel."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/beam",
          "https://muro-lang.dev/docs/lower-rust"
        ])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, paths, invalid} = OptionParser.parse(args, strict: switches(), aliases: aliases())

    with :ok <- check_invalid(invalid),
         {:ok, from} <- Muro.Lower.check_from(opts[:from]),
         :ok <- check_out(opts) do
      dispatch(from, paths, opts)
    else
      {:error, message} -> {:raise, "", message}
    end
  end

  defp dispatch("rust", paths, opts) do
    with :ok <- check_disallowed(opts, @beam_only_opts, "beam"),
         {:ok, muro_src} <- Muro.Lower.lower_files(paths, from: "rust", laws: opts[:laws]) do
      write_book(muro_src, opts[:out])
    else
      {:error, message} -> {:raise, "", message}
    end
  end

  defp dispatch("beam", paths, opts) do
    with :ok <- check_disallowed(opts, @rust_only_opts, "rust"),
         :ok <- check_positive(opts, :fuel, Beam.default_fuel()),
         :ok <- check_positive(opts, :max_states, Beam.default_max_states()),
         {:ok, reduction} <- Reduction.parse_mode(opts[:reduction]) do
      run_beam(paths, Keyword.put(opts, :reduction, reduction))
    else
      {:error, message} -> {:raise, "", message}
    end
  end

  defp run_beam(paths, opts) do
    print_muro? = opts[:print_muro] == true
    check_flag? = opts[:check] == true
    out_path = opts[:out]
    spec = opts[:spec]
    fuel = Keyword.get(opts, :fuel, Beam.default_fuel())
    max_states = Keyword.get(opts, :max_states, Beam.default_max_states())

    cond do
      paths == [] ->
        {:raise, "", "expected at least one .beam file"}

      print_muro? and check_flag? ->
        {:raise, "", "--print-muro and --check do not combine"}

      print_muro? and not is_nil(opts[:to]) ->
        {:raise, "", "--print-muro and --to do not combine"}

      not is_nil(out_path) and not is_nil(opts[:to]) ->
        {:raise, "", "--out and --to do not combine"}

      not is_nil(out_path) and check_flag? ->
        {:raise, "", "--out and --check do not combine"}

      not is_nil(out_path) and not is_nil(spec) and not print_muro? ->
        {:raise, "",
         "--out and --check do not combine; pass --print-muro to write the lowered book"}

      print_muro? or not is_nil(out_path) ->
        case Muro.Lower.lower_files(paths, from: "beam", spec: spec, fuel: fuel) do
          {:ok, src} -> write_book(src, out_path)
          {:error, msg} -> {:raise, "", msg}
        end

      is_nil(spec) ->
        if check_flag? do
          {:raise, "", "--check requires --spec PATH"}
        else
          {:raise, "",
           "pass --spec PATH to check interleavings, or --print-muro or -o PATH to write the lowered book"}
        end

      true ->
        version = "Muro v#{Mix.Tasks.Muro.version()}\n"

        case Beam.check(paths, spec,
               to: opts[:to],
               fuel: fuel,
               max_states: max_states,
               reduction: Keyword.get(opts, :reduction, :auto)
             ) do
          {:ok, report} ->
            {:ok, version <> Explorer.format_ok(report) <> "\n", ""}

          {:violation, report} ->
            lines = String.split(Explorer.format_violation(report), "\n")
            {:exit, 1, version, lines}

          {:error, msg} ->
            {:raise, "", msg}
        end
    end
  end

  defp write_book(muro_src, nil) do
    {:ok, Muro.CLI.ensure_nl(muro_src), ""}
  end

  defp write_book(muro_src, out_path) when is_binary(out_path) do
    case File.write(out_path, Muro.CLI.ensure_nl(muro_src)) do
      :ok ->
        {:ok, "", ""}

      {:error, reason} ->
        {:raise, "", "cannot write #{out_path}: #{:file.format_error(reason)}"}
    end
  end

  defp check_invalid([]), do: :ok
  defp check_invalid(invalid), do: {:error, "unknown option: #{inspect(invalid)}"}

  defp check_out(opts) do
    case Keyword.fetch(opts, :out) do
      {:ok, ""} -> {:error, "--out requires a file path"}
      _ -> :ok
    end
  end

  defp check_disallowed(opts, disallowed, target_front) do
    case Enum.find(disallowed, &Keyword.has_key?(opts, &1)) do
      nil -> :ok
      key -> {:error, "#{flag_name(key)} is only valid with --from #{target_front}"}
    end
  end

  defp flag_name(key), do: "--" <> (key |> Atom.to_string() |> String.replace("_", "-"))

  defp check_positive(opts, key, default) do
    n = Keyword.get(opts, key, default)

    if is_integer(n) and n >= 1 do
      :ok
    else
      {:error, "#{flag_name(key)} must be a positive integer"}
    end
  end
end
