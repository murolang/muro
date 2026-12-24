defmodule Muro.CLI.Lower do
  @moduledoc false

  alias Muro.Beam
  alias Muro.Beam.Explorer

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
          "Source front to lower from. Supported: beam, rust. Missing or unsupported values are refused."
      },
      %{
        name: :spec,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "Client-behaviour spec file for --from beam. Required in check mode. Optional with --print-muro when selecting one module among several .beam files."
      },
      %{
        name: :to,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "For --from beam: target .beam file for an OTP hot-upgrade check (v1 -> v2 via code_change/3). Does not combine with --print-muro."
      },
      %{
        name: :check,
        type: :boolean,
        default: "true when --spec is given without --print-muro",
        doc:
          "For --from beam: lower the input, type-check the lowered Muro book, and run the bounded OTP interleaving explorer against --spec."
      },
      %{
        name: :print_muro,
        type: :boolean,
        default: "false",
        doc:
          "For --from beam: lower the input, type-check the lowered Muro book, and write the lowered .muro source to standard output. Does not combine with --check."
      },
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Beam.default_fuel()),
        doc:
          "Fuel bound for type-checking the lowered book and normalizing each callback transition. out of fuel is not acceptance."
      },
      %{
        name: :max_states,
        type: :integer,
        value: "N",
        default: Integer.to_string(Beam.default_max_states()),
        doc:
          "Maximum reachable states explored in check mode. Exceeding N exits 1 and is not acceptance."
      },
      %{
        name: :out,
        short: "o",
        type: :string,
        value: "PATH",
        default: "standard output",
        doc:
          "For --from rust: write the lowered Muro book to PATH instead of standard output. Nothing is written when lowering is refused."
      },
      %{
        name: :laws,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "For --from rust: append Muro evidence definitions from PATH to the lowered book so muro check checks the lowered code and its laws together."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro lower lowers external compiled or source artifacts into Muro terms. With --from beam it reads compiled .beam files as Core Erlang through the core_v1 debug_info backend (covering Erlang gen_server and Elixir GenServer modules), refuses any construct outside the pure subset with module, function/arity, and file:line, type-checks the lowered Muro book, and either prints the lowered Muro (--print-muro) or checks every bounded interleaving of the client spec (and optional --to hot upgrade via code_change/3) under OTP per-sender FIFO semantics.
      """),
      Muro.CLI.Text.prose("""
      The explorer is a finite model check over the lowered terms for the stated client scripts and bounds. It is not a proof for unbounded clients or turns, and the lowering itself is not proved.
      """),
      Muro.CLI.Text.prose("""
      With --from rust it translates a pure source module into a Muro book so laws stated about the lowered definitions can be checked by muro check and optionally emitted back as host tests. Anything outside the documented Rust subset is refused with a line:col message naming the construct; nothing is silently approximated.
      """),
      Muro.CLI.Text.prose("""
      Integer arithmetic in the Rust subset uses explicit wrapping or checked methods (wrapping_add, wrapping_sub, wrapping_mul, wrapping_neg, checked_add, checked_sub, checked_mul, checked_div, checked_rem). Bare +, -, *, /, %, shifts, and as casts are refused so debug and release semantics cannot diverge.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro lower --from beam FILE.beam ... --spec SPEC.exs [--check]",
          "muro lower --from beam V1.beam --to V2.beam --spec SPEC.exs",
          "muro lower --from beam FILE.beam ... --print-muro",
          "muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"FILE.beam ...",
           "Required for --from beam. One or more compiled .beam files containing debug_info."},
          {"FILE.rs",
           "Required for --from rust. One source file in the language named by --from."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro lower --from beam server.beam --spec spec.exs",
           "Lower server.beam, check the lowered Muro, and explore spec.exs."},
          {"muro lower --from beam v1/server.beam --to v2/server.beam --spec spec.exs",
           "Check client interleavings and quiescent code_change/3 upgrade from v1 to v2."},
          {"muro lower --from beam server.beam --print-muro",
           "Lower server.beam and print the checked .muro book on stdout."},
          {"muro lower --from beam server.beam",
           "Exits 1. Pass --spec PATH to check, or --print-muro to print."},
          {"muro lower --from rust module.rs",
           "Lower module.rs and print the Muro book on standard output."},
          {"muro lower --from rust module.rs -o module.muro",
           "Write the lowered Muro book to module.muro."},
          {"muro lower --from python module.rs",
           "Exits 1. Unsupported --from language is refused."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "For --from beam in check mode, every explored interleaving satisfies the spec. With --print-muro, the lowered Muro book checked and was printed. For --from rust, the source file lowered cleanly and the Muro book was printed or written."},
          {"1",
           "For --from beam: a property violation (with counterexample trace), a construct outside the subset, a spec error, --max-states exceeded, out of fuel, or a bad flag. For --from rust: missing or unsupported --from, unreadable input or laws file, unwritable output path, or an out-of-subset construct refused with line:col."}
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

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      not positive?(opts, :fuel, Beam.default_fuel()) ->
        {:raise, "", "--fuel must be a positive integer"}

      not positive?(opts, :max_states, Beam.default_max_states()) ->
        {:raise, "", "--max-states must be a positive integer"}

      is_nil(opts[:from]) ->
        {:raise, "", "missing --from: --from is required (supported: beam, rust)"}

      opts[:from] == "beam" ->
        run_beam(paths, opts)

      opts[:from] == "rust" ->
        run_rust(paths, opts)

      true ->
        {:raise, "",
         "unknown --from #{opts[:from]} (unsupported --from #{inspect(opts[:from])}; supported: beam, rust)"}
    end
  end

  defp run_rust(paths, opts) do
    cond do
      beam_only?(opts) ->
        {:raise, "",
         "--spec, --to, --check, --print-muro, --fuel, and --max-states are for --from beam"}

      length(paths) != 1 ->
        {:raise, "", "expected one source file"}

      true ->
        lower_and_emit(hd(paths), opts)
    end
  end

  defp beam_only?(opts) do
    Enum.any?(
      [:spec, :to, :check, :print_muro, :fuel, :max_states],
      &Keyword.has_key?(opts, &1)
    )
  end

  defp lower_and_emit(path, opts) do
    case Muro.Lower.lower_file(path, from: opts[:from], laws: opts[:laws]) do
      {:ok, muro_src} ->
        case opts[:out] do
          nil ->
            {:ok, muro_src, ""}

          out_path ->
            case File.write(out_path, muro_src) do
              :ok ->
                {:ok, "", ""}

              {:error, reason} ->
                {:raise, "", "cannot write #{out_path}: #{:file.format_error(reason)}"}
            end
        end

      {:error, message} ->
        {:raise, "", message}
    end
  end

  defp run_beam(paths, opts) do
    print_muro? = opts[:print_muro] == true
    check_flag? = opts[:check] == true
    spec = opts[:spec]
    fuel = Keyword.get(opts, :fuel, Beam.default_fuel())
    max_states = Keyword.get(opts, :max_states, Beam.default_max_states())

    cond do
      Keyword.has_key?(opts, :out) or Keyword.has_key?(opts, :laws) ->
        {:raise, "", "--out and --laws are for --from rust"}

      paths == [] ->
        {:raise, "", "expected at least one .beam file"}

      print_muro? and check_flag? ->
        {:raise, "", "--print-muro and --check do not combine"}

      print_muro? and not is_nil(opts[:to]) ->
        {:raise, "", "--print-muro and --to do not combine"}

      print_muro? ->
        case Beam.print_muro(paths, spec: spec, fuel: fuel) do
          {:ok, src} -> {:ok, src, ""}
          {:error, msg} -> {:raise, "", msg}
        end

      is_nil(spec) ->
        if check_flag? do
          {:raise, "", "--check requires --spec PATH"}
        else
          {:raise, "", "pass --spec PATH to check interleavings, or --print-muro to print"}
        end

      true ->
        version = "Muro v#{Mix.Tasks.Muro.version()}\n"

        case Beam.check(paths, spec,
               to: opts[:to],
               fuel: fuel,
               max_states: max_states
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

  defp positive?(opts, key, default) do
    n = Keyword.get(opts, key, default)
    is_integer(n) and n >= 1
  end
end
