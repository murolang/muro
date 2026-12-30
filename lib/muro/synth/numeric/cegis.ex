defmodule Muro.Synth.Numeric.Cegis do
  @moduledoc false

  # General CEGIS + CEGAR synthesis loop for numeric PredProg policies.
  #
  # Searches for the smallest PredProg (or PolicyProg for k > 2 actions)
  # over automatically generated CSH-RL Feature Template Language features
  # (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
  #
  #   1. Generates features purely from generic templates (axis comparisons
  #      and small-integer linear combinations); never seeds domain rules.
  #   2. Filters candidates against concrete starts in `init-box` (feeding
  #      real counterexamples back to prune future candidates and generate
  #      adaptive thresholds).
  #   3. Verifies concrete survivors with coarse-to-fine hyperplane-tightened
  #      KD-tree CEGAR (`Muro.Synth.Numeric.Cegar`).
  #   4. Real CEGAR counterexamples feed back into CEGIS.
  #   5. Renders the full zero-axiom Muro certificate book deploying `eval`
  #      of the synthesized PredProg and gates acceptance solely on Muro's
  #      checker (`Muro.check_file/2`).

  alias Muro.Synth.Numeric.{Book, Cegar, Features, Host}

  @default_max_coeff 4
  @default_max_splits 250
  @default_max_depth 1
  @default_max_rounds 3

  @doc false
  def default_depth, do: 0

  @doc false
  def pred_size(true), do: 1
  def pred_size(false), do: 1
  def pred_size({:feat, _}), do: 1
  def pred_size({:not, q}), do: 1 + pred_size(q)
  def pred_size({:and, q, r}), do: 1 + pred_size(q) + pred_size(r)
  def pred_size({:or, q, r}), do: 1 + pred_size(q) + pred_size(r)

  @doc false
  def policy_size({:action, _}), do: 0
  def policy_size({:branch, p, tb, fb}), do: pred_size(p) + policy_size(tb) + policy_size(fb)

  @doc """
  Lazy stream of `PredProg` candidates over `features` up to `depth`,
  ordered by increasing depth and program size.
  """
  @spec pred_stream([Features.t()], non_neg_integer()) :: Enumerable.t()
  def pred_stream(features, max_depth \\ 0) when is_list(features) and max_depth >= 0 do
    Stream.flat_map(0..max_depth, fn d ->
      level_preds(features, d)
    end)
  end

  defp level_preds(features, 0) do
    [true, false] ++ Enum.map(features, &{:feat, &1})
  end

  defp level_preds(features, 1) do
    atoms = Enum.map(features, &{:feat, &1})
    nots = Enum.map(atoms, &{:not, &1})

    pairs =
      for {p, i} <- Enum.with_index(atoms),
          {q, j} <- Enum.with_index(atoms),
          i < j,
          op <- [:and, :or] do
        {op, p, q}
      end

    nots ++ pairs
  end

  defp level_preds(features, depth) when depth >= 2 do
    prev =
      0..(depth - 1)
      |> Enum.flat_map(&level_preds(features, &1))
      |> Enum.uniq()

    nots =
      for p <- prev, not match?({:not, _}, p) do
        {:not, p}
      end

    comb =
      for {p, i} <- Enum.with_index(prev),
          {q, j} <- Enum.with_index(prev),
          i < j,
          op <- [:and, :or] do
        {op, p, q}
      end

    (nots ++ comb)
    |> Enum.uniq()
    |> Enum.reject(&(&1 in prev))
  end

  @doc """
  Lazy stream of `PolicyProg` candidates for `actions` over `features`.
  For 2 actions `[a0, a1]`, yields `{:branch, pred, {:action, a0}, {:action, a1}}`
  for each `pred` in `pred_stream(features, max_depth)`.
  For `k > 2` actions, first yields 2-action branches over pairs of actions,
  then 2-predicate priority decision lists over triples of actions (structured
  so 3-action, 8-action InvertedPendulum, and multi-bit Swimmer policies share
  the same representation).
  """
  @spec policy_stream([String.t()], [Features.t()], non_neg_integer()) :: Enumerable.t()
  def policy_stream([a0, a1], features, max_depth) do
    pred_stream(features, max_depth)
    |> Stream.map(fn pred -> {:branch, pred, {:action, a0}, {:action, a1}} end)
  end

  def policy_stream(actions, features, max_depth) when length(actions) >= 3 do
    # 1. Single-branch policies (depth 0..max_depth) choosing among any ordered pair
    #    of distinct actions (smallest PolicyProgs first).
    pair_stream =
      Stream.flat_map(0..max_depth, fn d ->
        preds = level_preds(features, d)

        Stream.flat_map(preds, fn pred ->
          for {a0, i} <- Enum.with_index(actions),
              {a1, j} <- Enum.with_index(actions),
              i < j do
            {:branch, pred, {:action, a0}, {:action, a1}}
          end
        end)
      end)

    # 2. Two-predicate decision lists (p0 -> a0, else if p1 -> a1, else a2)
    #    over depth-0 features, enabling deadband / multi-mode policies.
    atoms = Enum.map(features, &{:feat, &1})

    triple_stream =
      Stream.flat_map(atoms, fn p0 ->
        Stream.flat_map(atoms, fn p1 ->
          if p0 == p1 do
            []
          else
            for a0 <- actions,
                a1 <- actions,
                a2 <- actions,
                a0 != a1 and a0 != a2 and a1 != a2 do
              {:branch, p0, {:action, a0}, {:branch, p1, {:action, a1}, {:action, a2}}}
            end
          end
        end)
      end)

    Stream.concat(pair_stream, triple_stream)
  end

  @doc """
  Run the full numeric CEGIS + CEGAR synthesis and Muro certification loop on `path`.
  """
  def run(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    depth = Keyword.get(opts, :depth, default_depth())
    max_depth = Keyword.get(opts, :max_depth, max(depth, @default_max_depth))
    max_coeff = Keyword.get(opts, :max_coeff, @default_max_coeff)
    max_splits = Keyword.get(opts, :max_splits, @default_max_splits)
    max_rounds = Keyword.get(opts, :max_rounds, @default_max_rounds)
    anchor = Keyword.get(opts, :anchor, Path.dirname(Path.expand(path)))
    regen_cmd = Keyword.get(opts, :regen_cmd)
    checker = Keyword.get(opts, :checker, fn file, f -> Muro.check_file(file, fuel: f) end)
    host_opts = Keyword.take(opts, [:fuel, :book])

    t0 = System.monotonic_time(:millisecond)

    case Host.open(path, host_opts) do
      {:error, _kind, _msg} = err ->
        err

      {:ok, host} ->
        initial_starts = Cegar.sample_box_points(host.init_box, 17)

        state = %{
          host: host,
          cex_starts: initial_starts,
          cex_log: [],
          considered: 0,
          cegar_attempts: 0,
          depth: depth,
          max_depth: max_depth,
          max_coeff: max_coeff,
          max_splits: max_splits,
          max_rounds: max_rounds,
          fuel: fuel,
          anchor: anchor,
          regen_cmd: regen_cmd,
          checker: checker,
          t0: t0
        }

        search_rounds(state, 0)
    end
  end

  defp search_rounds(state, round) when round >= state.max_rounds do
    elapsed = System.monotonic_time(:millisecond) - state.t0

    {:ok,
     %{
       status: :empty,
       program: nil,
       book: nil,
       versions: [state.considered, 0],
       cex: Enum.reverse(state.cex_log),
       certificate: nil,
       features: round_features(state, round - 1) |> Enum.map(&Features.render/1),
       considered: state.considered,
       enum_ms: elapsed,
       lines: [
         "numeric CEGAR/CEGIS: no certified PredProg found within #{state.max_rounds} rounds " <>
           "(#{state.considered} candidates evaluated, #{state.cegar_attempts} CEGAR checks, #{elapsed} ms)"
       ]
     }}
  end

  defp search_rounds(state, round) do
    features = round_features(state, round)
    cur_depth = min(state.depth + round, state.max_depth)
    candidates = policy_stream(state.host.actions, features, cur_depth)

    case scan_candidates(candidates, state, features) do
      {:certified, result} ->
        {:ok, result}

      {:storage_error, msg} ->
        {:error, :storage, msg}

      {:exhausted, state2} ->
        search_rounds(state2, round + 1)
    end
  end

  defp round_features(state, round) do
    coeff = state.max_coeff + round * 2
    cex_coords = if round == 0, do: [], else: state.cex_starts
    include_multi = round >= 2 and state.host.num_dims >= 3

    Features.generate(state.host.num_dims, state.host.bias,
      max_coeff: coeff,
      cex_coords: cex_coords,
      include_multi: include_multi
    )
  end

  defp scan_candidates(candidates, state, features) do
    Enum.reduce_while(candidates, {:exhausted, state}, fn pol, {:exhausted, st} ->
      st = %{st | considered: st.considered + 1}

      case concrete_filter(st.host, pol, st.cex_starts) do
        {:fail, start_coords, fail_step, fail_coords} ->
          cex_entry = %{
            carrier: start_coords,
            predicted: Book.render_policy_comment(pol),
            oracle: nil,
            fed: start_coords not in st.cex_starts,
            pair: nil,
            agrees: nil,
            reason:
              "concrete failure at step #{fail_step}: #{inspect(fail_coords, charlists: :as_lists)}"
          }

          cex_starts2 =
            if start_coords in st.cex_starts,
              do: st.cex_starts,
              else: [start_coords | st.cex_starts]

          {:cont,
           {:exhausted, %{st | cex_starts: cex_starts2, cex_log: [cex_entry | st.cex_log]}}}

        :ok ->
          st = %{st | cegar_attempts: st.cegar_attempts + 1}

          case Cegar.verify(st.host, pol, max_splits: st.max_splits) do
            {:safe, cegar} ->
              case certify_book(st, pol, cegar, features) do
                {:ok, result} ->
                  {:halt, {:certified, result}}

                {:error, :storage, msg} ->
                  {:halt, {:storage_error, msg}}

                {:error, :render, reason} ->
                  cex_entry = %{
                    carrier: nil,
                    predicted: Book.render_policy_comment(pol),
                    oracle: nil,
                    fed: false,
                    pair: nil,
                    agrees: nil,
                    reason: "certificate generation refused: #{reason}"
                  }

                  {:cont, {:exhausted, %{st | cex_log: [cex_entry | st.cex_log]}}}

                {:error, reason} ->
                  cex_entry = %{
                    carrier: nil,
                    predicted: Book.render_policy_comment(pol),
                    oracle: nil,
                    fed: false,
                    pair: nil,
                    agrees: nil,
                    reason: "checker refused generated book: #{reason}"
                  }

                  {:cont, {:exhausted, %{st | cex_log: [cex_entry | st.cex_log]}}}
              end

            {:real_cex, cex} ->
              cex_entry = %{
                carrier: cex.start,
                predicted: Book.render_policy_comment(pol),
                oracle: nil,
                fed: cex.start not in st.cex_starts,
                pair: nil,
                agrees: nil,
                reason:
                  "CEGAR real counterexample at step #{cex.fail_step} (path #{cex.path_len}, splits #{cex.splits})"
              }

              cex_starts2 =
                if cex.start in st.cex_starts,
                  do: st.cex_starts,
                  else: [cex.start | st.cex_starts]

              {:cont,
               {:exhausted, %{st | cex_starts: cex_starts2, cex_log: [cex_entry | st.cex_log]}}}

            {:budget_exhausted, _detail} ->
              {:cont, {:exhausted, st}}

            {:out_of_fuel, _detail} ->
              {:cont, {:exhausted, st}}
          end
      end
    end)
  end

  defp concrete_filter(host, pol, starts) do
    Enum.reduce_while(starts, :ok, fn start_coords, :ok ->
      case Cegar.simulate_concrete(host, pol, start_coords, host.horizon) do
        {:ok, _total_rew} -> {:cont, :ok}
        {:fail, step, coords} -> {:halt, {:fail, start_coords, step, coords}}
      end
    end)
  end

  defp certify_book(state, pol, cegar, features) do
    case Book.render(state.host, pol, cegar, state.anchor, regen_cmd: state.regen_cmd) do
      {:error, reason} ->
        {:error, :render, format_reason(reason)}

      {:ok, book_text} ->
        # Check the generated policy book in the anchor directory using
        # `Muro.Synth.Book.check/3` so relative imports resolve identically to
        # the output book and unwritable directories return `{:error, :storage, msg}`.
        case Muro.Synth.Book.check(book_text, state.anchor, fn tmp_path ->
               state.checker.(tmp_path, state.fuel)
             end) do
          {:error, :storage, msg} ->
            {:error, :storage, msg}

          result when result == :ok or (is_tuple(result) and elem(result, 0) == :ok) ->
            elapsed = System.monotonic_time(:millisecond) - state.t0
            pol_text = Book.render_policy_comment(pol)

            lines = [
              "numeric CEGAR/CEGIS: certified #{pol_text}",
              "features: #{length(features)} generated; candidates evaluated: #{state.considered}; CEGAR checks: #{state.cegar_attempts}",
              "CEGAR invariant: #{cegar.reachable_leaves} reachable safe leaves (#{cegar.splits} refinements, #{elapsed} ms)",
              "checker accepted policy book with CSH-RL certificate (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1, zero axioms)"
            ]

            {:ok,
             %{
               status: :certified,
               program: pol,
               program_text: pol_text,
               book: book_text,
               versions: [state.considered, 1],
               cex: Enum.reverse(state.cex_log),
               certificate: "cegar-cshrl",
               features: Enum.map(features, &Features.render/1),
               considered: state.considered,
               enum_ms: elapsed,
               cegar: %{
                 reachable_leaves: cegar.reachable_leaves,
                 total_leaves: cegar.total_leaves,
                 splits: cegar.splits
               },
               lines: lines
             }}

          {:error, reason} ->
            {:error, format_reason(reason)}
        end
    end
  end

  defp format_reason(msg) when is_binary(msg), do: msg
  defp format_reason(other), do: inspect(other)
end
