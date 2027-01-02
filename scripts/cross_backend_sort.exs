# Single-command runner for the cross-backend odd-even sorting demo.
#
# Usage:
#   mix run scripts/cross_backend_sort.exs
#   mix run scripts/cross_backend_sort.exs --gpu
#   mix run scripts/cross_backend_sort.exs --no-gpu
#   mix run scripts/cross_backend_sort.exs --elems 9,3,7,1,3
#   mix run scripts/cross_backend_sort.exs --elems "" --passes 4
#   mix run scripts/cross_backend_sort.exs --passes 8
#
# mix muro.check accepts examples/cross_backend_sort.muro with zero axioms
# and zero holes (which does not make every theorem unconditional). Length,
# permutation, and multiplicity hold unconditionally for every List U32; the
# per-pass 0-1 progress invariant is proved for List Bool (not a conjunct of
# SortSpecU32); U32 orderedness of sortU32 assumes AllPairsLeiSound (discharged
# for Val8, the eight values 0, 1, 3, 7, 19, 42, 99, 255, and demo-sort-spec;
# not for open U32). passVec agreement is bounded (one pass for lengths 0..5,
# full runs to sortU32 for lengths 2..4, and the eight closed default demo hops).
# Emitted backends and MCS1 crossings are tested, not certified (#679 after #673).

Code.require_file("cross_backend_sort/tour.ex", __DIR__)

{opts, rest, invalid} =
  OptionParser.parse(System.argv(),
    strict: [gpu: :boolean, elems: :string, passes: :integer, book: :string]
  )

parse_elems_opt = fn
  nil ->
    {:ok, nil}

  "" ->
    {:ok, []}

  raw when is_binary(raw) ->
    parts =
      raw
      |> String.split(",", trim: true)
      |> Enum.map(&String.trim/1)

    Enum.reduce_while(parts, {:ok, []}, fn token, {:ok, acc} ->
      case Integer.parse(token) do
        {v, ""} when v >= 0 and v <= 0xFFFF_FFFF ->
          {:cont, {:ok, acc ++ [v]}}

        _ ->
          {:halt, {:error, {:invalid_elem, token}}}
      end
    end)
end

cond do
  invalid != [] or rest != [] ->
    IO.puts(
      :stderr,
      "usage: mix run scripts/cross_backend_sort.exs [--gpu | --no-gpu] [--elems u32,u32,...] [--passes N] [--book PATH]"
    )

    System.halt(1)

  true ->
    case parse_elems_opt.(opts[:elems]) do
      {:error, reason} ->
        IO.puts(:stderr, "cross-backend sort failed: #{inspect(reason)}")
        System.halt(1)

      {:ok, parsed_elems} ->
        gpu_opt =
          case Keyword.fetch(opts, :gpu) do
            {:ok, false} -> false
            {:ok, true} -> true
            :error -> :auto
          end

        tour_opts =
          [gpu: gpu_opt] ++
            if(parsed_elems != nil, do: [elems: parsed_elems], else: []) ++
            if(Keyword.has_key?(opts, :passes), do: [passes: opts[:passes]], else: []) ++
            if(book = opts[:book], do: [book: book], else: [])

        case Muro.CrossBackendSort.run_tour(tour_opts) do
          {:ok, report} ->
            IO.write(Muro.CrossBackendSort.format_report(report))

          {:error, {:gpu_requires_positive_passes, n} = reason} ->
            IO.puts(
              :stderr,
              "cross-backend sort failed: --gpu requires at least 1 pass so a GPU hop executes (got #{n} passes): #{inspect(reason)}"
            )

            System.halt(1)

          {:error, reason} ->
            IO.puts(:stderr, "cross-backend sort failed: #{inspect(reason)}")
            System.halt(1)
        end
    end
end
