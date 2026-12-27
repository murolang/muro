defmodule Muro.CLI.Run do
  @moduledoc false

  @doc false
  def switches, do: Enum.map(options(), &{&1.name, &1.type})

  @doc false
  def options do
    [
      %{
        name: :decimal,
        type: :integer,
        value: "N",
        default: "none",
        doc:
          "Print a rational (Rq or Q) or interval (Iv) result to N decimal places (N >= 0). Single rationals round half to even. Interval bounds round outward (lower bound down, upper bound up) using exact host integer arithmetic. Refused for any other result type."
      },
      %{
        name: :fuel,
        type: :integer,
        value: "N",
        default: Integer.to_string(Muro.Check.default_fuel()),
        doc:
          "The checker's fuel for the book. out of fuel is not acceptance and it is not a type error."
      }
    ]
  end

  @doc false
  def help do
    Muro.CLI.Text.page([
      Muro.CLI.Text.prose("""
      muro run checks a book, evaluates one public run definition applied to literal arguments, and prints its value. If the book does not check, muro run prints the checker's diagnostics on standard error and exits 1. Spec, evidence, and run internal definitions are refused. Evaluation compiles the emitted Elixir module in-process so pinned Nat operations use native arbitrary-precision integer arithmetic, and prints values in Muro syntax: integers for Nat and machine words, lists as [a, b], pairs as (a, b), constructors as name args, rationals as reduced p/q, and intervals as [lo, hi].
      """),
      Muro.CLI.Text.section(
        "USAGE",
        Muro.CLI.Text.pre([
          "muro run path.muro DEF [ARGS...] [--decimal N] [--fuel N]"
        ])
      ),
      Muro.CLI.Text.section(
        "ARGUMENTS",
        Muro.CLI.Text.arguments([
          {"path.muro", "Required. The book to check before evaluating DEF."},
          {"DEF", "Required. The name of a public run definition in the book or its imports."},
          {"ARGS",
           "Optional literal arguments matching DEF's parameters: Nat, U8, U32, U64, I64, WBool (wtrue/wfalse), Opt (wnone or wsome <literal>), Unit (tt), Atom (:name), String, Bytes or Slice (b\"...\"), nullary constructors of non-indexed data types, rationals (p, p/q, or decimal for Rq), and intervals ([lo, hi] or rational for Iv)."}
        ])
      ),
      Muro.CLI.Text.section("OPTIONS", Muro.CLI.Text.options(options())),
      Muro.CLI.Text.section(
        "EXAMPLES",
        Muro.CLI.Text.examples([
          {"muro run book.muro one", "Check book.muro and print the value of one."},
          {"muro run book.muro one 0", "Exits 1. Wrong arity for one."}
        ])
      ),
      Muro.CLI.Text.section(
        "EXIT CODES",
        Muro.CLI.Text.exits([
          {"0", "The book checked and DEF evaluated and printed its value."},
          {"1",
           "The book did not check, DEF is unknown or not a public run, DEF takes an erased argument, an F32 refusal applies, arity does not match, an argument is not a valid literal, the result is a stream or function that cannot be printed, --decimal does not apply to the result, evaluation fails (evaluation failed), or a flag is invalid."}
        ])
      ),
      Muro.CLI.Text.section(
        "LEARN MORE",
        Muro.CLI.Text.pre([
          "https://muro-lang.dev/docs/run",
          "https://muro-lang.dev/docs/binary"
        ])
      )
    ])
  end

  @doc false
  def run(args) when is_list(args) do
    {opts, positional, invalid} = OptionParser.parse(args, strict: switches())
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    decimal = Keyword.get(opts, :decimal)

    cond do
      invalid != [] ->
        {:raise, "", "unknown option: #{inspect(invalid)}"}

      not (is_integer(fuel) and fuel >= 1) ->
        {:raise, "", "--fuel must be a positive integer"}

      not (is_nil(decimal) or (is_integer(decimal) and decimal >= 0)) ->
        {:raise, "", "--decimal must be a non-negative integer"}

      length(positional) < 2 ->
        {:raise, "", "usage: mix muro.run path.muro DEF [ARGS...] [--decimal N] [--fuel N]"}

      true ->
        [path, def_name | call_args] = positional

        case Muro.Run.eval(path, def_name, call_args, fuel: fuel, decimal: decimal) do
          {:ok, text} -> {:ok, text <> "\n", ""}
          {:error, message} -> {:raise, "", message}
        end
    end
  end
end
