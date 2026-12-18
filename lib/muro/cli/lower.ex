defmodule Muro.CLI.Lower do
  @moduledoc false

  alias Muro.Beam
  alias Muro.Beam.Explorer

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :from,
        type: :string,
        value: "LANG",
        default: "none (required)",
        doc: "Source front to lower from. Supported: beam."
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
        name: :check,
        type: :boolean,
        default: "true when --spec is given without --print-muro",
        doc:
          "Lower the input, type-check the lowered Muro book, and run the bounded OTP interleaving explorer against --spec."
      },
      %{
        name: :print_muro,
        type: :boolean,
        default: "false",
        doc:
          "Lower the input, type-check the lowered Muro book, and write the lowered .muro source to standard output. Does not combine with --check."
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
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro lower lowers external compiled or source artifacts into Muro terms. With --from beam it reads compiled .beam files as Core Erlang through the core_v1 debug_info backend (covering Erlang gen_server and Elixir GenServer modules), refuses any construct outside the pure subset with module, function/arity, and file:line, type-checks the lowered Muro book, and either prints the lowered Muro (--print-muro) or checks every bounded interleaving of the client spec under OTP per-sender FIFO semantics.
      """),
      Muro.CLI.Text.prose("""
      The explorer is a finite model check over the lowered terms for the stated client scripts and bounds. It is not a proof for unbounded clients or turns, and the lowering itself is not proved.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro lower --from beam FILE.beam ... --spec SPEC.exs [--check]",
          "muro lower --from beam FILE.beam ... --print-muro"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"FILE.beam ...", "Required. One or more compiled .beam files containing debug_info."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro lower --from beam server.beam --spec spec.exs",
           "Lower server.beam, check the lowered Muro, and explore spec.exs."},
          {"muro lower --from beam server.beam --print-muro",
           "Lower server.beam and print the checked .muro book on stdout."},
          {"muro lower --from beam server.beam",
           "Exits 1. Pass --spec PATH to check, or --print-muro to print."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0",
           "In check mode, every explored interleaving satisfies the spec. With --print-muro, the lowered Muro book checked and was printed."},
          {"1",
           "A property violation (with counterexample trace), a construct outside the subset, a spec error, --max-states exceeded, out of fuel, or a bad flag."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre(["https://muro-lang.dev/docs/beam"])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, paths, invalid} = OptionParser.parse(args, strict: switches())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      not positive?(opts, :fuel, Beam.default_fuel()) ->
        {:raise, "", "--fuel must be a positive integer"}

      not positive?(opts, :max_states, Beam.default_max_states()) ->
        {:raise, "", "--max-states must be a positive integer"}

      is_nil(opts[:from]) ->
        {:raise, "", "--from is required (supported: beam)"}

      opts[:from] != "beam" ->
        {:raise, "", "unknown --from #{opts[:from]} (supported: beam)"}

      true ->
        run_beam(paths, opts)
    end
  end

  defp run_beam(paths, opts) do
    print_muro? = opts[:print_muro] == true
    check_flag? = opts[:check] == true
    spec = opts[:spec]
    fuel = Keyword.get(opts, :fuel, Beam.default_fuel())
    max_states = Keyword.get(opts, :max_states, Beam.default_max_states())

    cond do
      paths == [] ->
        {:raise, "", "expected at least one .beam file"}

      print_muro? and check_flag? ->
        {:raise, "", "--print-muro and --check do not combine"}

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

        case Beam.check(paths, spec, fuel: fuel, max_states: max_states) do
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
