defmodule Muro.Synth.Procedure.Numeric do
  @moduledoc """
  CEGAR/CEGIS synthesis procedure for environments with numeric states.

  `run/2` runs coarse-to-fine hyperplane-tightened KD-tree CEGAR coupled
  with smallest-PredProg CEGIS over automatically generated CSH-RL Feature
  Template Language features
  (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).

  `generate/1`, `evaluate/2`, and `rank/1` implement `Muro.Synth.Procedure`:
  `generate/1` yields candidate `PredProg`s lazily over numeric features;
  `evaluate/2` checks a candidate against concrete starts and optional
  CEGAR verification under a strict `:fuel` bound; `rank/1` drops
  unfinished evaluations and orders finished candidates by smaller size,
  higher score, certified status, fewer CEGAR reachable leaves, and
  earlier input.
  """

  @behaviour Muro.Synth.Procedure

  alias Muro.Synth.Numeric.{Cegar, Cegis, Features, HopperRunner}

  @doc """
  Run numeric CEGAR/CEGIS synthesis and certification on `path`.
  """
  def run(path, opts \\ []) when is_binary(path) and is_list(opts) do
    Cegis.run(path, opts)
  end

  @doc """
  Lazily yield candidate `PredProg`s over numeric features.

  Reads `:features` (if provided) or generates them via
  `Muro.Synth.Numeric.Features.generate/3` from `:num_dims` and `:bias`.
  `:depth` defaults to 0. Returns a lazy `Stream`, never a list, and
  spends no fuel.
  """
  @impl true
  def generate(context) when is_map(context) do
    depth = Map.get(context, :depth, 0)

    unless is_integer(depth) and depth >= 0 do
      raise ArgumentError, "depth must be a non-negative integer"
    end

    features =
      case Map.fetch(context, :features) do
        {:ok, list} when is_list(list) ->
          list

        :error ->
          num_dims = Map.fetch!(context, :num_dims)
          bias = Map.get(context, :bias, 0)
          max_coeff = Map.get(context, :max_coeff, 4)
          cex_coords = Map.get(context, :cex_coords, [])
          Features.generate(num_dims, bias, max_coeff: max_coeff, cex_coords: cex_coords)
      end

    Cegis.pred_stream(features, depth)
  end

  @doc """
  Evaluate one numeric `PredProg` or `PolicyProg` candidate under `:fuel`.

  Context keys:
    * `:fuel` - non-negative integer budget (default: `Muro.Check.default_fuel/0`).
      Each concrete simulation step or CEGAR refinement consumes 1 unit of fuel.
    * `:host` - optional opened numeric host (from `Muro.Synth.Numeric.Host.open/2`)
      for concrete rollout and CEGAR verification.
    * `:starts` - list of biased coordinate vectors to test concretely (defaults
      to sampled points of `host.init_box` when `:host` is present, or `[]`).
    * `:observations` - optional list of `{coords, boolean}` pairs when evaluating
      a `PredProg` directly without a `:host`.
    * `:verify_cegar` - when true and `:host` is present, runs CEGAR after
      concrete starts pass (default: `true`).
    * `:max_splits` - CEGAR refinement cap (default: `Cegar.default_max_splits/0`).
    * `:score` - optional scoring function `score.(candidate)` (default: `fn _ -> 0 end`).
  """
  @impl true
  def evaluate(candidate, context) when is_map(context) do
    fuel = Map.get(context, :fuel, Muro.Check.default_fuel())
    score_fn = Map.get(context, :score, fn _ -> 0 end)

    cond do
      not (is_integer(fuel) and fuel >= 0) ->
        raise ArgumentError, "fuel must be a non-negative integer"

      not is_function(score_fn, 1) ->
        raise ArgumentError, "score must be a function of the candidate"

      Map.has_key?(context, :host) ->
        eval_with_host(candidate, context, fuel, score_fn)

      true ->
        eval_observations(candidate, Map.get(context, :observations, []), fuel, score_fn)
    end
  end

  defp eval_observations(candidate, [], fuel, score_fn) do
    {:ok,
     %{
       candidate: candidate,
       agrees: true,
       certified: false,
       score: score_fn.(candidate),
       fuel_left: fuel
     }}
  end

  defp eval_observations(candidate, observations, fuel, score_fn) when is_list(observations) do
    Enum.reduce_while(observations, {:ok, true, fuel}, fn {coords, expected}, {:ok, true, left} ->
      if left <= 0 do
        {:halt, :out_of_fuel}
      else
        case eval_pred_budget(candidate, coords, left) do
          :out_of_fuel ->
            {:halt, :out_of_fuel}

          {:ok, value, rest} ->
            if value == expected do
              {:cont, {:ok, true, rest}}
            else
              {:halt, {:ok, false, rest}}
            end
        end
      end
    end)
    |> case do
      :out_of_fuel ->
        {:out_of_fuel, %{candidate: candidate}}

      {:ok, agrees, left} ->
        {:ok,
         %{
           candidate: candidate,
           agrees: agrees,
           certified: false,
           score: score_fn.(candidate),
           fuel_left: left
         }}
    end
  end

  defp eval_pred_budget(_pred, _coords, 0), do: :out_of_fuel
  defp eval_pred_budget(true, _coords, fuel), do: {:ok, true, fuel - 1}
  defp eval_pred_budget(false, _coords, fuel), do: {:ok, false, fuel - 1}
  defp eval_pred_budget({:feat, f}, coords, fuel), do: {:ok, Features.eval(f, coords), fuel - 1}

  defp eval_pred_budget({:not, q}, coords, fuel) do
    case eval_pred_budget(q, coords, fuel - 1) do
      {:ok, v, rest} -> {:ok, not v, rest}
      :out_of_fuel -> :out_of_fuel
    end
  end

  defp eval_pred_budget({:and, q, r}, coords, fuel) do
    case eval_pred_budget(q, coords, fuel - 1) do
      :out_of_fuel -> :out_of_fuel
      {:ok, false, rest} -> {:ok, false, rest}
      {:ok, true, rest} -> eval_pred_budget(r, coords, rest)
    end
  end

  defp eval_pred_budget({:or, q, r}, coords, fuel) do
    case eval_pred_budget(q, coords, fuel - 1) do
      :out_of_fuel -> :out_of_fuel
      {:ok, true, rest} -> {:ok, true, rest}
      {:ok, false, rest} -> eval_pred_budget(r, coords, rest)
    end
  end

  defp eval_with_host(candidate, context, fuel, score_fn) do
    host = Map.fetch!(context, :host)

    if host.mode == :q40 do
      eval_with_q40_host(candidate, host, context, fuel, score_fn)
    else
      eval_with_box_host(candidate, host, context, fuel, score_fn)
    end
  end

  defp eval_with_q40_host(candidate, host, context, fuel, score_fn) do
    starts = Map.get(context, :starts, [host.init_coords])
    horizon = Map.get(context, :horizon, host.horizon)
    pol_term = host.encode_policy.(candidate)

    case q40_walk_budget(host, pol_term, starts, horizon, fuel) do
      :out_of_fuel ->
        {:out_of_fuel, %{candidate: candidate}}

      {:fail, cex, left} ->
        {:ok,
         %{
           candidate: candidate,
           agrees: false,
           certified: false,
           cex: cex,
           score: score_fn.(candidate),
           fuel_left: left
         }}

      {:ok, total_reward, left} ->
        {:ok,
         %{
           candidate: candidate,
           agrees: true,
           certified: false,
           concrete_reward: total_reward,
           score: score_fn.(candidate),
           fuel_left: left
         }}
    end
  end

  defp q40_walk_budget(_host, _pol_term, [], _horizon, fuel), do: {:ok, 0, fuel}

  defp q40_walk_budget(host, pol_term, starts, horizon, fuel) do
    Enum.reduce_while(starts, {:ok, 0, fuel}, fn start, {:ok, rew_acc, left} ->
      if left <= 0 do
        {:halt, :out_of_fuel}
      else
        case simulate_q40_budget(host, pol_term, start, horizon, left) do
          :out_of_fuel ->
            {:halt, :out_of_fuel}

          {:fail, step, coords, rest} ->
            {:halt, {:fail, %{start: start, fail_step: step, fail_coords: coords}, rest}}

          {:ok, rew, rest} ->
            {:cont, {:ok, rew_acc + rew, rest}}
        end
      end
    end)
  end

  defp simulate_q40_budget(host, pol_term, start_coords, horizon, fuel) do
    s0 = host.mk_state.(start_coords)
    sim_q40_loop(host, pol_term, s0, 0, horizon, 0, fuel)
  end

  defp sim_q40_loop(_host, _pol_term, _s, step, horizon, rew, fuel) when step >= horizon do
    {:ok, rew, fuel}
  end

  defp sim_q40_loop(_host, _pol_term, _s, _step, _horizon, _rew, 0), do: :out_of_fuel

  defp sim_q40_loop(host, pol_term, s, step, horizon, rew, fuel) do
    act = host.eval_policy_term.(pol_term, s)
    out = host.step_raw.(s, act)
    {s_next, r_q40, healthy} = host.unpack_step_out.(out)

    if healthy do
      sim_q40_loop(host, pol_term, s_next, step + 1, horizon, rew + r_q40, fuel - 1)
    else
      {:fail, step, host.get_coords.(s_next), fuel - 1}
    end
  end

  defp eval_with_box_host(candidate, host, context, fuel, score_fn) do
    pol = to_policy_prog(candidate, host.actions)
    starts = Map.get(context, :starts, Cegar.sample_box_points(host.init_box, 9))
    verify_cegar = Map.get(context, :verify_cegar, true)
    max_splits = Map.get(context, :max_splits, Cegar.default_max_splits())

    case concrete_walk_budget(host, pol, starts, fuel) do
      :out_of_fuel ->
        {:out_of_fuel, %{candidate: candidate}}

      {:fail, cex, left} ->
        {:ok,
         %{
           candidate: candidate,
           agrees: false,
           certified: false,
           cex: cex,
           score: score_fn.(candidate),
           fuel_left: left
         }}

      {:ok, total_reward, left} ->
        if verify_cegar do
          case Cegar.verify(host, pol, max_splits: max_splits, fuel: left) do
            {:out_of_fuel, _} ->
              {:out_of_fuel, %{candidate: candidate}}

            {:safe, cegar} ->
              {:ok,
               %{
                 candidate: candidate,
                 agrees: true,
                 certified: true,
                 cegar: cegar,
                 concrete_reward: total_reward,
                 score: score_fn.(candidate),
                 fuel_left: cegar.fuel_left
               }}

            {:real_cex, cex} ->
              {:ok,
               %{
                 candidate: candidate,
                 agrees: false,
                 certified: false,
                 cex: cex,
                 score: score_fn.(candidate),
                 fuel_left: cex.fuel_left
               }}

            {:budget_exhausted, detail} ->
              {:ok,
               %{
                 candidate: candidate,
                 agrees: true,
                 certified: false,
                 cegar: detail,
                 concrete_reward: total_reward,
                 score: score_fn.(candidate),
                 fuel_left: detail.fuel_left
               }}
          end
        else
          {:ok,
           %{
             candidate: candidate,
             agrees: true,
             certified: false,
             concrete_reward: total_reward,
             score: score_fn.(candidate),
             fuel_left: left
           }}
        end
    end
  end

  defp concrete_walk_budget(_host, _pol, [], fuel), do: {:ok, 0, fuel}

  defp concrete_walk_budget(host, pol, starts, fuel) do
    Enum.reduce_while(starts, {:ok, 0, fuel}, fn start, {:ok, rew_acc, left} ->
      if left <= 0 do
        {:halt, :out_of_fuel}
      else
        case simulate_budget(host, pol, start, host.horizon, left) do
          :out_of_fuel ->
            {:halt, :out_of_fuel}

          {:fail, step, coords, rest} ->
            {:halt, {:fail, %{start: start, fail_step: step, fail_coords: coords}, rest}}

          {:ok, rew, rest} ->
            {:cont, {:ok, rew_acc + rew, rest}}
        end
      end
    end)
  end

  defp simulate_budget(host, pol, start_coords, horizon, fuel) do
    s0 = host.mk_state.(start_coords)
    sim_budget_loop(host, pol, s0, start_coords, 0, horizon, 0, fuel)
  end

  defp sim_budget_loop(_host, _pol, _s, _coords, step, horizon, rew, fuel) when step >= horizon do
    {:ok, rew, fuel}
  end

  defp sim_budget_loop(_host, _pol, _s, _coords, _step, _horizon, _rew, 0) do
    :out_of_fuel
  end

  defp sim_budget_loop(host, pol, s, coords, step, horizon, rew, fuel) do
    if not Cegar.point_in_box?(coords, host.safe_box) do
      {:fail, step, coords, fuel - 1}
    else
      act = Cegar.eval_policy(pol, coords)
      {s_next, r} = host.step.(s, act)

      if r < host.reward_max do
        {:fail, step, coords, fuel - 1}
      else
        next_coords = host.get_coords.(s_next)

        if not Cegar.point_in_box?(next_coords, host.safe_box) do
          {:fail, step + 1, next_coords, fuel - 1}
        else
          sim_budget_loop(host, pol, s_next, next_coords, step + 1, horizon, rew + r, fuel - 1)
        end
      end
    end
  end

  defp to_policy_prog({:action, _} = pol, _actions), do: pol
  defp to_policy_prog({:branch, _, _, _} = pol, _actions), do: pol
  defp to_policy_prog({:periodic, _, _} = pol, _actions), do: pol
  defp to_policy_prog({:factored, _, _, _} = pol, _actions), do: pol
  defp to_policy_prog(pred, [a0, a1 | _]), do: {:branch, pred, {:action, a0}, {:action, a1}}

  @doc """
  Order finished evaluations, dropping `{:out_of_fuel, _}` results.

  Ordering:
    1. Smaller candidate size first (`pred_size` / `policy_size`)
    2. Higher `:score`
    3. Certified (`:certified == true`) before uncertified
    4. Fewer CEGAR reachable leaves (if verified)
    5. Earlier input index
  """
  @impl true
  def rank(evaluated) when is_list(evaluated) do
    evaluated
    |> Enum.with_index()
    |> Enum.flat_map(fn
      {{:ok, detail}, index} when is_map(detail) -> [{detail, index}]
      {_other, _index} -> []
    end)
    |> Enum.sort_by(fn {detail, index} ->
      {
        candidate_size(detail.candidate),
        -number_score(detail),
        if(Map.get(detail, :certified, false), do: 0, else: 1),
        cegar_leaves(detail),
        index
      }
    end)
    |> Enum.map(fn {detail, _index} -> {:ok, detail} end)
  end

  defp candidate_size({:action, _} = pol), do: Cegis.policy_size(pol)
  defp candidate_size({:branch, _, _, _} = pol), do: Cegis.policy_size(pol)
  defp candidate_size({:periodic, _, _} = pol), do: Cegis.policy_size(pol)
  defp candidate_size({:factored, _, _, _} = pol), do: Cegis.policy_size(pol)
  defp candidate_size({:q40_policy, _} = pol), do: HopperRunner.policy_size(pol)
  defp candidate_size({:hopper_policy, _, _, _} = pol), do: HopperRunner.policy_size(pol)
  defp candidate_size(pred), do: Cegis.pred_size(pred)

  defp number_score(%{score: score}) when is_number(score), do: score
  defp number_score(_), do: 0

  defp cegar_leaves(%{cegar: %{reachable_leaves: n}}) when is_integer(n), do: n
  defp cegar_leaves(_), do: 1_000_000_000
end
