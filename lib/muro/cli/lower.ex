defmodule Muro.CLI.Lower do
  @moduledoc false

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
        default: "required",
        doc:
          "Source language to lower from. Accepted values: rust. Missing or unsupported values are refused."
      },
      %{
        name: :out,
        short: "o",
        type: :string,
        value: "PATH",
        default: "standard output",
        doc:
          "Write the lowered Muro book to PATH instead of standard output. Nothing is written when lowering is refused."
      },
      %{
        name: :laws,
        type: :string,
        value: "PATH",
        default: "none",
        doc:
          "Append Muro evidence definitions from PATH to the lowered book so muro check checks the lowered code and its laws together."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro lower translates a pure source module into a Muro book so laws stated about the lowered definitions can be checked by muro check and optionally emitted back as host tests. The first frontend is rust. Anything outside the documented subset is refused with a line:col message naming the construct; nothing is silently approximated.
      """),
      Muro.CLI.Text.prose("""
      Integer arithmetic in the Rust subset uses explicit wrapping or checked methods (wrapping_add, wrapping_sub, wrapping_mul, wrapping_neg, checked_add, checked_sub, checked_mul, checked_div, checked_rem). Bare +, -, *, /, %, shifts, and as casts are refused so debug and release semantics cannot diverge.
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro lower --from rust FILE.rs [--laws LAWS] [-o OUT.muro]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"FILE.rs", "Required. One source file in the language named by --from."}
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
          {"muro lower --from python module.rs",
           "Exits 1. Unsupported --from language is refused."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0", "The source file lowered cleanly and the Muro book was printed or written."},
          {"1",
           "Missing or unsupported --from, unreadable input or laws file, unwritable output path, or an out-of-subset construct refused with line:col."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre(["https://muro-lang.dev/docs/lower-rust"])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, paths, invalid} = OptionParser.parse(args, strict: switches(), aliases: aliases())

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      not Keyword.has_key?(opts, :from) ->
        {:raise, "", "missing --from (supported: #{Enum.join(Muro.Lower.frontends(), ", ")})"}

      length(paths) != 1 ->
        {:raise, "", "expected one source file"}

      true ->
        lower_and_emit(hd(paths), opts)
    end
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
end
