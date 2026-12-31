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

  alias Muro.Synth.Numeric.{Book, Cegar, Features, HopperCegis, Host}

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
  def policy_size({:periodic, prog, _period}), do: policy_size(prog)

  def policy_size({:factored, _ctor, axis_progs, _period}),
    do: Enum.reduce(axis_progs, 0, fn p, acc -> acc + policy_size(p) end)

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
    book_opt = Keyword.get(opts, :book)

    case resolve_gpu_rollout_book(path, book_opt, fuel) do
      {:gpu_rollout, book} ->
        Muro.Synth.Numeric.GpuRollout.run(path, Keyword.put(opts, :book, book))

      {:error, _kind, _msg} = err ->
        err

      :standard ->
        run_standard(path, opts)
    end
  end

  defp resolve_gpu_rollout_book(_path, book, _fuel) when is_list(book) do
    if Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(book),
      do: {:gpu_rollout, book},
      else: :standard
  end

  defp resolve_gpu_rollout_book(path, nil, fuel) do
    case Muro.Load.file(path, fuel: fuel) do
      {:error, msg} ->
        {:error, :book, msg}

      {:ok, book} ->
        if Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(book),
          do: {:gpu_rollout, book},
          else: :standard
    end
  end

  defp run_standard(path, opts) do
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

      {:ok, %{mode: :q40} = host} ->
        HopperCegis.run_host(host, opts)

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

        if host.mode == :graded or host.action_spec.kind == :factored do
          search_graded_rounds(state, 0)
        else
          search_rounds(state, 0)
        end
    end
  end

  @graded_periods [1, 4, 8, 12, 16, 20]

  defp search_graded_rounds(state, round) when round >= state.max_rounds do
    elapsed = System.monotonic_time(:millisecond) - state.t0

    {:ok,
     %{
       status: :empty,
       program: nil,
       book: nil,
       versions: [state.considered, 0],
       cex: Enum.reverse(state.cex_log),
       certificate: nil,
       features: round_features(state, max(round - 1, 0)) |> Enum.map(&Features.render/1),
       considered: state.considered,
       enum_ms: elapsed,
       lines: [
         "numeric CEGAR/CEGIS: no certified graded policy found within #{state.max_rounds} rounds " <>
           "(#{state.considered} candidates evaluated, #{state.cegar_attempts} CEGAR checks, #{elapsed} ms)"
       ]
     }}
  end

  defp search_graded_rounds(state, round) do
    result =
      Enum.reduce_while(@graded_periods, {:exhausted, state}, fn period, {:exhausted, st} ->
        {features, candidates} = graded_period_candidates(st, round, period)

        case scan_graded_period(candidates, st, features, period) do
          {:certified, res} -> {:halt, {:certified, res}}
          {:storage_error, msg} -> {:halt, {:storage_error, msg}}
          {:exhausted, st2} -> {:cont, {:exhausted, st2}}
        end
      end)

    case result do
      {:certified, res} -> {:ok, res}
      {:storage_error, msg} -> {:error, :storage, msg}
      {:exhausted, state2} -> search_graded_rounds(state2, round + 1)
    end
  end

  defp graded_period_candidates(state, round, 1) do
    features =
      Features.generate(state.host.num_dims, state.host.bias,
        max_coeff: min(state.max_coeff, 2 + round),
        cex_coords: if(round == 0, do: [], else: state.cex_starts),
        include_multi: false
      )

    candidates =
      case state.host.action_spec do
        %{kind: :flat, actions: actions} ->
          const_cands = Enum.map(actions, &{:action, &1})

          Stream.concat(
            const_cands,
            policy_stream(actions, features, min(state.depth + round, 1))
          )

        %{kind: :factored, ctor: ctor, axes: axes} ->
          # Memoryless factored linear policies: constant + depth-0 axis branches.
          top_feats = Enum.take(features, 12)

          per_axis =
            Enum.map(axes, fn %{ctors: ctors} ->
              consts = Enum.map(ctors, &{:action, &1})

              branches =
                for f <- top_feats,
                    {c0, i} <- Enum.with_index(ctors),
                    {c1, j} <- Enum.with_index(ctors),
                    i < j do
                  {:branch, {:feat, f}, {:action, c0}, {:action, c1}}
                end

              consts ++ branches
            end)

          bounded_cartesian(per_axis, 512)
          |> Enum.map(fn tuple -> {:factored, ctor, tuple, 1} end)
      end

    {features, candidates}
  end

  defp graded_period_candidates(state, round, period) when period >= 2 do
    osc_feats = Features.generate_osc(period, include_non_half: round >= 1)

    candidates =
      case state.host.action_spec do
        %{kind: :flat, actions: actions} ->
          # Deduplicate periodic flat policies by canonical waveform on 0..P-1.
          raw =
            for f <- osc_feats,
                {a0, i} <- Enum.with_index(actions),
                {a1, j} <- Enum.with_index(actions),
                i < j do
              {:periodic, {:branch, {:feat, f}, {:action, a0}, {:action, a1}}, period}
            end

          Enum.uniq_by(raw, &periodic_waveform(&1, period))

        %{kind: :factored, ctor: ctor, axes: axes} ->
          # Build canonical deduplicated per-axis periodic square-wave programs.
          # Axis 0 places offset == 0 first (canonical phase origin) so phase-shift
          # equivalents are explored cleanly without missing non-symmetric starts.
          per_axis =
            axes
            |> Enum.with_index()
            |> Enum.map(fn {%{ctors: ctors}, axis_idx} ->
              ordered_feats =
                if axis_idx == 0 do
                  Enum.sort_by(osc_feats, fn f ->
                    {if(f.offset == 0, do: 0, else: 1), f.offset}
                  end)
                else
                  osc_feats
                end

              branches =
                for f <- ordered_feats,
                    {c0, i} <- Enum.with_index(ctors),
                    {c1, j} <- Enum.with_index(ctors),
                    i < j do
                  {:branch, {:feat, f}, {:action, c0}, {:action, c1}}
                end

              consts = Enum.map(ctors, &{:action, &1})

              (branches ++ consts)
              |> Enum.uniq_by(fn prog ->
                for phi <- 0..(period - 1), do: Cegar.eval_policy_at(prog, phi, [])
              end)
            end)

          # Stream products ordered by axis 0 first (offset == 0 wave before shifted),
          # deduplicated by full action waveform.
          factored_periodic_stream(ctor, per_axis, period)
      end

    {osc_feats, candidates}
  end

  defp periodic_waveform(pol, period) do
    for phi <- 0..(period - 1), do: Cegar.eval_policy_at(pol, phi, [])
  end

  defp factored_periodic_stream(ctor, per_axis, period) do
    # Cap per-axis combination search for higher arities while keeping 2-axis exhaustive
    # over the offset-0 origin slice (and bounded beyond).
    limit = if length(per_axis) <= 2, do: 4096, else: 1024

    bounded_cartesian(per_axis, limit)
    |> Enum.map(fn tuple -> {:factored, ctor, tuple, period} end)
    |> Enum.uniq_by(&periodic_waveform(&1, period))
  end

  defp bounded_cartesian([], _limit), do: [[]]

  defp bounded_cartesian([head | tail], limit) do
    rest = bounded_cartesian(tail, limit)

    Stream.flat_map(head, fn h ->
      Stream.map(rest, fn t -> [h | t] end)
    end)
    |> Enum.take(limit)
  end

  defp scan_graded_period(candidates, state, features, period) do
    center = Enum.map(state.host.init_box, fn {lo, hi} -> div(lo + hi, 2) end)
    quick_steps = min(state.host.horizon, max(6 * period, 96))
    full_steps = min(state.host.horizon, max(8 * period, 160))

    # Stage 1: fast concrete filter across candidates, ranking survivors by
    # highest steady-state tail rate so CEGAR attempts the strongest candidates
    # first (acceptance is still gated strictly by CEGAR + Muro's checker).
    {survivors_rev, st1} =
      Enum.reduce(candidates, {[], state}, fn pol, {acc, st} ->
        st = %{st | considered: st.considered + 1}

        case Cegar.simulate_graded(st.host, pol, center, quick_steps, 0) do
          {:ok, _tot, _tr, _tn} ->
            case graded_concrete_filter(st.host, pol, st.cex_starts, full_steps) do
              {:ok, min_rate_num, min_rate_den} ->
                {[{pol, min_rate_num / max(min_rate_den, 1)} | acc], st}

              {:fail, start_coords, reason} ->
                cex_starts2 =
                  if start_coords in st.cex_starts,
                    do: st.cex_starts,
                    else: [start_coords | st.cex_starts]

                cex_entry = %{
                  carrier: start_coords,
                  predicted: Book.render_policy_comment(pol),
                  oracle: nil,
                  fed: start_coords not in st.cex_starts,
                  pair: nil,
                  agrees: nil,
                  reason: reason
                }

                {acc, %{st | cex_starts: cex_starts2, cex_log: [cex_entry | st.cex_log]}}
            end

          _fail ->
            {acc, st}
        end
      end)

    ranked_survivors =
      survivors_rev
      |> Enum.sort_by(fn {_pol, rate} -> -rate end)
      |> Enum.take(4)

    # Stage 2: run graded CEGAR + Muro certification on top concrete survivors.
    Enum.reduce_while(ranked_survivors, {:exhausted, st1}, fn {pol, _rate}, {:exhausted, st} ->
      st = %{st | cegar_attempts: st.cegar_attempts + 1}

      case Cegar.verify_graded(st.host, pol, max_splits: st.max_splits) do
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
          cex_starts2 =
            if cex.start in st.cex_starts,
              do: st.cex_starts,
              else: [cex.start | st.cex_starts]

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

          {:cont,
           {:exhausted, %{st | cex_starts: cex_starts2, cex_log: [cex_entry | st.cex_log]}}}

        {:budget_exhausted, _detail} ->
          {:cont, {:exhausted, st}}

        {:out_of_fuel, _detail} ->
          {:cont, {:exhausted, st}}
      end
    end)
  end

  defp graded_concrete_filter(host, pol, starts, steps) do
    Enum.reduce_while(starts, {:ok, nil, nil}, fn start_coords, {:ok, best_n, best_d} ->
      case Cegar.simulate_graded(host, pol, start_coords, steps, 0) do
        {:ok, _tot, tail_rew, tail_n} ->
          if is_nil(best_n) or tail_rew * best_d < best_n * tail_n do
            {:cont, {:ok, tail_rew, tail_n}}
          else
            {:cont, {:ok, best_n, best_d}}
          end

        {:fail_safe, step, coords} ->
          {:halt,
           {:fail, start_coords,
            "concrete safety failure at step #{step}: #{inspect(coords, charlists: :as_lists)}"}}

        {:fail_rate, tail_rew, tail_n, _coords} ->
          {:halt,
           {:fail, start_coords,
            "concrete tail rate #{tail_rew}/#{tail_n} below target #{host.target_rate_num}/#{host.target_rate_den}"}}
      end
    end)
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

            cegar_stats =
              %{
                reachable_leaves: cegar.reachable_leaves,
                total_leaves: cegar.total_leaves,
                splits: cegar.splits
              }
              |> maybe_put(:period, Map.get(cegar, :period))
              |> maybe_put(:cert_rate_num, Map.get(cegar, :cert_rate_num))
              |> maybe_put(:cert_rate_den, Map.get(cegar, :cert_rate_den))
              |> maybe_put(:phi_max, Map.get(cegar, :phi_max))

            rate_line =
              case Map.get(cegar, :cert_rate_num) do
                nil ->
                  []

                rnum ->
                  rden = Map.fetch!(cegar, :cert_rate_den)
                  pmax = Map.fetch!(cegar, :phi_max)
                  per = Map.fetch!(cegar, :period)
                  net = rnum - state.host.reward_offset * rden

                  [
                    "certified graded rate: #{rnum}/#{rden} (net +#{net}/#{rden}, period #{per}, phi_max #{pmax})"
                  ]
              end

            lines =
              [
                "numeric CEGAR/CEGIS: certified #{pol_text}",
                "features: #{length(features)} generated; candidates evaluated: #{state.considered}; CEGAR checks: #{state.cegar_attempts}",
                "CEGAR invariant: #{cegar.reachable_leaves} reachable safe leaves (#{cegar.splits} refinements, #{elapsed} ms)"
              ] ++
                rate_line ++
                [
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
               cegar: cegar_stats,
               lines: lines
             }}

          {:error, reason} ->
            {:error, format_reason(reason)}
        end
    end
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, val), do: Map.put(map, key, val)

  defp format_reason(msg) when is_binary(msg), do: msg
  defp format_reason(other), do: inspect(other)
end
