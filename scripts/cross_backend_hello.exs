# Single-command runner for the cross-backend hello world demo.
#
# Usage:
#   mix run scripts/cross_backend_hello.exs
#   mix run scripts/cross_backend_hello.exs --gpu
#   mix run scripts/cross_backend_hello.exs --no-gpu
#   mix run scripts/cross_backend_hello.exs --steps-per-hop 2
#
# Tested, not certified. Certification is tracked in issue #679 after #673.

Code.require_file("cross_backend_hello/tour.ex", __DIR__)

{opts, rest, invalid} =
  OptionParser.parse(System.argv(),
    strict: [gpu: :boolean, steps_per_hop: :integer, book: :string]
  )

cond do
  invalid != [] or rest != [] ->
    IO.puts(
      :stderr,
      "usage: mix run scripts/cross_backend_hello.exs [--gpu | --no-gpu] [--steps-per-hop N] [--book PATH]"
    )

    System.halt(1)

  true ->
    gpu_opt =
      case Keyword.fetch(opts, :gpu) do
        {:ok, false} -> false
        {:ok, true} -> true
        :error -> :auto
      end

    tour_opts =
      [gpu: gpu_opt, steps_per_hop: Keyword.get(opts, :steps_per_hop, 1)] ++
        if(book = opts[:book], do: [book: book], else: [])

    case Muro.CrossBackendHello.run_tour(tour_opts) do
      {:ok, report} ->
        IO.write(Muro.CrossBackendHello.format_report(report))

      {:error, reason} ->
        IO.puts(:stderr, "cross-backend hello world failed: #{inspect(reason)}")
        System.halt(1)
    end
end
