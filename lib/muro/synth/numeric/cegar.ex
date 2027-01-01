defmodule Muro.Synth.Numeric.Cegar do
  @moduledoc false

  # General hyperplane-tightened KD-tree CEGAR verifier for numeric
  # environments and PredProg / PolicyProg policies.
  #
  # Starts from a single coarse box covering `safe-box`. Whenever an
  # abstract path reaches a box outside `safe-box`, concretization checks
  # concrete starts in the initial cell:
  #   * If a concrete start fails `safe-box` (or earns reward < reward-max),
  #     returns `{:real_cex, detail}` for CEGIS feedback.
  #   * Otherwise, the counterexample is spurious and the responsible cell
  #     on the abstract path is refined by bisecting its widest dimension.
  #
  # When all reachable transitions stay inside `safe-box`, unreachable
  # leaves are pruned to `:fail` and concrete witnesses are collected for
  # the CSH-RL finite abstraction section (`embed` / `abs-section`,
  # https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).

  alias Muro.Synth.Numeric.Features

  @default_max_splits 250

  @type box :: [{non_neg_integer(), non_neg_integer()}]
  @type pred ::
          true
          | false
          | {:feat, Features.t()}
          | {:not, pred()}
          | {:and, pred(), pred()}
          | {:or, pred(), pred()}
  @type policy_prog ::
          {:action, String.t()}
          | {:branch, pred(), policy_prog(), policy_prog()}
          | {:periodic, policy_prog(), pos_integer()}
          | {:factored, String.t(), [policy_prog()], pos_integer()}
  @type tree ::
          :fail
          | {:leaf, box()}
          | {:leaf, box(), non_neg_integer()}
          | {:split, non_neg_integer(), non_neg_integer(), tree(), tree()}

  @doc false
  def default_max_splits, do: @default_max_splits

  @doc """
  Return the controller period `P >= 1` of a policy program.
  """
  @spec policy_period(policy_prog()) :: pos_integer()
  def policy_period({:factored, _ctor, _axes, period}), do: period
  def policy_period({:periodic, _prog, period}), do: period
  def policy_period(_pol), do: 1

  @doc """
  Evaluate a numeric `PredProg` on biased coordinates (at phase 0).
  """
  @spec eval_pred(pred(), [non_neg_integer()]) :: boolean()
  def eval_pred(pred, coords), do: eval_pred_at(pred, 0, coords)

  @doc """
  Evaluate a numeric or periodic `PredProg` at phase `phi` and biased coordinates.
  """
  @spec eval_pred_at(pred(), non_neg_integer(), [non_neg_integer()]) :: boolean()
  def eval_pred_at(true, _phi, _coords), do: true
  def eval_pred_at(false, _phi, _coords), do: false
  def eval_pred_at({:feat, f}, phi, coords), do: Features.eval_at(f, phi, coords)
  def eval_pred_at({:not, q}, phi, coords), do: not eval_pred_at(q, phi, coords)

  def eval_pred_at({:and, q, r}, phi, coords),
    do: eval_pred_at(q, phi, coords) and eval_pred_at(r, phi, coords)

  def eval_pred_at({:or, q, r}, phi, coords),
    do: eval_pred_at(q, phi, coords) or eval_pred_at(r, phi, coords)

  @doc """
  Evaluate a `PolicyProg` on biased coordinates (at phase 0), returning the chosen action key.
  """
  @spec eval_policy(policy_prog(), [non_neg_integer()]) :: String.t()
  def eval_policy(pol, coords), do: eval_policy_at(pol, 0, coords)

  @doc """
  Evaluate a flat, periodic, or factored `PolicyProg` at phase `phi` and biased coordinates.
  """
  @spec eval_policy_at(policy_prog(), non_neg_integer(), [non_neg_integer()]) :: String.t()
  def eval_policy_at({:action, a}, _phi, _coords), do: a

  def eval_policy_at({:branch, pred, tb, fb}, phi, coords) do
    if eval_pred_at(pred, phi, coords),
      do: eval_policy_at(tb, phi, coords),
      else: eval_policy_at(fb, phi, coords)
  end

  def eval_policy_at({:periodic, prog, _period}, phi, coords) do
    eval_policy_at(prog, phi, coords)
  end

  def eval_policy_at({:factored, ctor, axis_progs, _period}, phi, coords) do
    vals = Enum.map(axis_progs, &eval_policy_at(&1, phi, coords))
    "(#{ctor} #{Enum.join(vals, " ")})"
  end

  @doc """
  Sound linear inequality box tightening matching Muro's `tighten-le-box` bit-for-bit.
  Tightens `box` under `sum_i ls_i * u_i + c_l <= sum_i rs_i * u_i + c_r`.
  """
  @spec tighten_le(
          [non_neg_integer()],
          non_neg_integer(),
          [non_neg_integer()],
          non_neg_integer(),
          box()
        ) ::
          [box()]
  def tighten_le(ls, c_l, rs, c_r, box) do
    if length(ls) > length(box) or length(rs) > length(box) do
      [box]
    else
      lhs_min = box_lin_min(ls, box) + c_l
      rhs_max = box_lin_max(rs, box) + c_r

      if lhs_min <= rhs_max do
        walked = tighten_walk(box, ls, rs, c_l, c_r, lhs_min, rhs_max, 0, 0)
        if Enum.all?(walked, fn {lo, hi} -> lo <= hi end), do: [walked], else: []
      else
        []
      end
    end
  end

  defp box_lin_min([], _), do: 0
  defp box_lin_min(_, []), do: 0
  defp box_lin_min([w | wr], [{lo, _hi} | br]), do: w * lo + box_lin_min(wr, br)

  defp box_lin_max([], _), do: 0
  defp box_lin_max(_, []), do: 0
  defp box_lin_max([w | wr], [{_lo, hi} | br]), do: w * hi + box_lin_max(wr, br)

  defp tighten_walk([], _ls, _rs, _c_l, _c_r, _lhs_min, _rhs_max, _pre_l, _pre_r), do: []

  defp tighten_walk([{lo, hi} | br], ls, rs, c_l, c_r, lhs_min, rhs_max, pre_l, pre_r) do
    {wl, lt} = nhead_tail(ls)
    {wr, rt} = nhead_tail(rs)

    other_max = pre_r + box_lin_max(rt, br) + c_r
    other_min = pre_l + box_lin_min(lt, br) + c_l

    lo2 =
      if wr == 0 do
        lo
      else
        diff = max(lhs_min - other_max, 0)
        max(lo, div(diff + (wr - 1), wr))
      end

    hi2 =
      if wl == 0 do
        hi
      else
        diff = max(rhs_max - other_min, 0)
        min(hi, div(diff, wl))
      end

    [
      {lo2, hi2}
      | tighten_walk(
          br,
          lt,
          rt,
          c_l,
          c_r,
          lhs_min,
          rhs_max,
          pre_l + wl * lo,
          pre_r + wr * hi
        )
    ]
  end

  defp nhead_tail([]), do: {0, []}
  defp nhead_tail([h | t]), do: {h, t}

  @doc """
  Sound predicate box tightening matching Muro's `tighten-pred` bit-for-bit.
  """
  @spec tighten_pred(pred(), boolean(), box()) :: [box()]
  def tighten_pred(pred, bit, box), do: tighten_pred_at(pred, 0, bit, box)

  @doc """
  Phase-aware sound predicate box tightening matching Muro's `tighten-pred` bit-for-bit.
  """
  @spec tighten_pred_at(pred(), non_neg_integer(), boolean(), box()) :: [box()]
  def tighten_pred_at({:feat, %{kind: :osc} = f}, phi, bit, box) do
    if Features.eval_at(f, phi, []) == bit, do: [box], else: []
  end

  def tighten_pred_at({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, _phi, true, box) do
    tighten_le(ps, cl + 1, ns, cr, box)
  end

  def tighten_pred_at({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, _phi, false, box) do
    tighten_le(ns, cr, ps, cl, box)
  end

  def tighten_pred_at(true, _phi, true, box), do: [box]
  def tighten_pred_at(true, _phi, false, _box), do: []
  def tighten_pred_at(false, _phi, true, _box), do: []
  def tighten_pred_at(false, _phi, false, box), do: [box]
  def tighten_pred_at({:not, q}, phi, bit, box), do: tighten_pred_at(q, phi, not bit, box)

  def tighten_pred_at({:and, q, r}, phi, true, box) do
    Enum.flat_map(tighten_pred_at(q, phi, true, box), &tighten_pred_at(r, phi, true, &1))
  end

  def tighten_pred_at({:and, q, r}, phi, false, box) do
    tighten_pred_at(q, phi, false, box) ++ tighten_pred_at(r, phi, false, box)
  end

  def tighten_pred_at({:or, q, r}, phi, true, box) do
    tighten_pred_at(q, phi, true, box) ++ tighten_pred_at(r, phi, true, box)
  end

  def tighten_pred_at({:or, q, r}, phi, false, box) do
    Enum.flat_map(tighten_pred_at(q, phi, false, box), &tighten_pred_at(r, phi, false, &1))
  end

  @doc """
  Collect all `{tightened_box, action}` pairs reachable from `box` under `policy_prog`.
  Matches Muro's `policy-bl-valid-bool` order.
  """
  @spec policy_branches(policy_prog(), [box()]) :: [{box(), String.t()}]
  def policy_branches(pol, boxes), do: policy_branches_at(pol, 0, boxes)

  @doc """
  Phase-aware branch collection matching Muro's `policy-bl-check` order.
  """
  @spec policy_branches_at(policy_prog(), non_neg_integer(), [box()]) :: [{box(), String.t()}]
  def policy_branches_at(_pol, _phi, []), do: []

  def policy_branches_at({:action, act}, _phi, boxes) do
    Enum.map(boxes, fn b -> {b, act} end)
  end

  def policy_branches_at({:branch, pred, tb, fb}, phi, boxes) do
    t_boxes = Enum.flat_map(boxes, &tighten_pred_at(pred, phi, true, &1))
    f_boxes = Enum.flat_map(boxes, &tighten_pred_at(pred, phi, false, &1))
    policy_branches_at(tb, phi, t_boxes) ++ policy_branches_at(fb, phi, f_boxes)
  end

  def policy_branches_at({:periodic, prog, _period}, phi, boxes) do
    policy_branches_at(prog, phi, boxes)
  end

  def policy_branches_at({:factored, ctor, axis_progs, _period}, phi, boxes) do
    states = Enum.map(boxes, fn b -> {b, []} end)

    final_states =
      Enum.reduce(axis_progs, states, fn ap, acc ->
        Enum.flat_map(acc, fn {b, vals} ->
          policy_branches_at(ap, phi, [b])
          |> Enum.map(fn {tb, v} -> {tb, vals ++ [v]} end)
        end)
      end)

    Enum.map(final_states, fn {tb, vals} ->
      {tb, "(#{ctor} #{Enum.join(vals, " ")})"}
    end)
  end

  @doc """
  Distinct action names occurring in reachable syntactic branches of `policy_prog`.
  """
  @spec policy_actions(policy_prog()) :: [String.t()]
  def policy_actions({:periodic, prog, _period}), do: policy_actions(prog)

  def policy_actions({:factored, ctor, axis_progs, _period}) do
    axis_vals = Enum.map(axis_progs, &policy_actions/1)
    cartesian_vals(axis_vals) |> Enum.map(fn vs -> "(#{ctor} #{Enum.join(vs, " ")})" end)
  end

  def policy_actions(pol) do
    collect_policy_actions(pol, []) |> Enum.reverse() |> Enum.uniq()
  end

  defp cartesian_vals([]), do: [[]]

  defp cartesian_vals([head | tail]) do
    rest = cartesian_vals(tail)
    for h <- head, t <- rest, do: [h | t]
  end

  defp collect_policy_actions({:action, a}, acc), do: [a | acc]
  defp collect_policy_actions({:branch, true, tb, _fb}, acc), do: collect_policy_actions(tb, acc)
  defp collect_policy_actions({:branch, false, _tb, fb}, acc), do: collect_policy_actions(fb, acc)

  defp collect_policy_actions({:branch, _pred, tb, fb}, acc) do
    collect_policy_actions(fb, collect_policy_actions(tb, acc))
  end

  @doc """
  Return sorted state dimension indices referenced anywhere in `policy_prog`.
  """
  @spec policy_used_dims(policy_prog()) :: [non_neg_integer()]
  def policy_used_dims({:action, _}), do: []
  def policy_used_dims({:periodic, prog, _}), do: policy_used_dims(prog)

  def policy_used_dims({:factored, _ctor, axis_progs, _}) do
    axis_progs |> Enum.flat_map(&policy_used_dims/1) |> Enum.uniq() |> Enum.sort()
  end

  def policy_used_dims({:branch, pred, tb, fb}) do
    (pred_used_dims(pred) ++ policy_used_dims(tb) ++ policy_used_dims(fb))
    |> Enum.uniq()
    |> Enum.sort()
  end

  defp pred_used_dims(true), do: []
  defp pred_used_dims(false), do: []
  defp pred_used_dims({:feat, f}), do: Features.used_dims(f)
  defp pred_used_dims({:not, q}), do: pred_used_dims(q)
  defp pred_used_dims({:and, q, r}), do: Enum.uniq(pred_used_dims(q) ++ pred_used_dims(r))
  defp pred_used_dims({:or, q, r}), do: Enum.uniq(pred_used_dims(q) ++ pred_used_dims(r))

  @doc """
  Return whether `policy_prog` references phase (`oscFeat` or period > 1).
  """
  @spec policy_uses_phase?(policy_prog()) :: boolean()
  def policy_uses_phase?({:periodic, _prog, p}), do: p > 1
  def policy_uses_phase?({:factored, _ctor, _axes, p}), do: p > 1
  def policy_uses_phase?({:action, _}), do: false

  def policy_uses_phase?({:branch, pred, tb, fb}) do
    pred_uses_phase?(pred) or policy_uses_phase?(tb) or policy_uses_phase?(fb)
  end

  defp pred_uses_phase?({:feat, f}), do: Features.uses_phase?(f)
  defp pred_uses_phase?({:not, q}), do: pred_uses_phase?(q)
  defp pred_uses_phase?({:and, q, r}), do: pred_uses_phase?(q) or pred_uses_phase?(r)
  defp pred_uses_phase?({:or, q, r}), do: pred_uses_phase?(q) or pred_uses_phase?(r)
  defp pred_uses_phase?(_), do: false

  @doc """
  Run concrete simulation of `policy_prog` from `start_coords` for up to `steps`.
  Returns `:ok` with `{total_reward, visited_coords}` or `{:fail, step, coords}`.
  """
  @spec simulate_concrete(map(), policy_prog(), [non_neg_integer()], non_neg_integer()) ::
          {:ok, non_neg_integer()} | {:fail, non_neg_integer(), [non_neg_integer()]}
  def simulate_concrete(host, policy_prog, start_coords, steps) do
    s0 = host.mk_state.(start_coords)
    sim_loop(host, policy_prog, s0, start_coords, 0, steps, 0)
  end

  defp sim_loop(_host, _pol, _s, _coords, step, max_steps, total_rew) when step >= max_steps do
    {:ok, total_rew}
  end

  defp sim_loop(host, pol, s, coords, step, max_steps, total_rew) do
    if not point_in_box?(coords, host.safe_box) do
      {:fail, step, coords}
    else
      act = eval_policy(pol, coords)
      {s_next, rew} = host.step.(s, act)

      if rew < host.reward_max do
        {:fail, step, coords}
      else
        next_coords = host.get_coords.(s_next)

        if not point_in_box?(next_coords, host.safe_box) do
          {:fail, step + 1, next_coords}
        else
          sim_loop(host, pol, s_next, next_coords, step + 1, max_steps, total_rew + rew)
        end
      end
    end
  end

  @doc """
  Run coarse-to-fine hyperplane-tightened KD-tree CEGAR to verify `policy_prog`
  from every start in `host.init_box`.

  Options:
    * `:max_splits` - maximum number of cell refinements (default: 250)
    * `:fuel` - optional fuel budget; each refinement consumes 1 unit.
  """
  @spec verify(map(), policy_prog(), keyword()) ::
          {:safe, map()}
          | {:real_cex, map()}
          | {:budget_exhausted, map()}
          | {:out_of_fuel, map()}
  def verify(host, policy_prog, opts \\ []) do
    max_splits = Keyword.get(opts, :max_splits, @default_max_splits)
    fuel = Keyword.get(opts, :fuel, :infinity)

    if not box_sub?(host.init_box, host.safe_box) do
      bad_start =
        Enum.zip(host.init_box, host.safe_box)
        |> Enum.map(fn {{lo, hi}, {slo, shi}} ->
          cond do
            lo < slo -> lo
            hi > shi -> hi
            true -> div(lo + hi, 2)
          end
        end)

      {:real_cex,
       %{
         start: bad_start,
         fail_step: 0,
         fail_coords: bad_start,
         splits: 0,
         path_len: 1,
         fuel_left: fuel
       }}
    else
      init_tree = {:leaf, 0, host.safe_box}
      cache = %{0 => compute_next_boxes(host, policy_prog, host.safe_box)}
      cegar_loop(host, policy_prog, init_tree, 1, cache, 0, max_splits, fuel)
    end
  end

  defp cegar_loop(_host, _pol, _tree, _next_id, _cache, splits, _max_splits, 0) do
    {:out_of_fuel, %{splits: splits}}
  end

  defp cegar_loop(host, pol, tree, next_id, cache, splits, max_splits, fuel) do
    leaves = collect_id_leaves(tree, %{})
    init_ids = query_ids(tree, host.init_box, []) |> Enum.uniq()

    case bfs_reachable(tree, leaves, cache, host.safe_box, init_ids) do
      {:safe, seen} ->
        pruned = prune_tree(tree, seen)
        {witnesses, out_witness} = collect_witnesses(host, pol, pruned)

        {:safe,
         %{
           tree: pruned,
           total_leaves: map_size(leaves),
           reachable_leaves: MapSet.size(seen),
           splits: splits,
           witnesses: witnesses,
           out_witness: out_witness,
           fuel_left: fuel
         }}

      {:unsafe, bad_id, parents} ->
        path = reconstruct_path(bad_id, parents)
        start_id = List.last(path)
        start_cell = Map.fetch!(leaves, start_id)
        cex_region = intersect_boxes(start_cell, host.init_box)

        # Concretization: check whether the abstract counterexample corresponds
        # to a real concrete failure from `start_cell ∩ init_box`.
        case check_concrete_cex(host, pol, cex_region, max(length(path) + 8, 64)) do
          {:real_cex, detail} ->
            {:real_cex,
             Map.merge(detail, %{splits: splits, path_len: length(path), fuel_left: fuel})}

          :spurious ->
            if splits >= max_splits do
              {:budget_exhausted, %{splits: splits, leaves: map_size(leaves), fuel_left: fuel}}
            else
              case pick_split_target(path, leaves) do
                :unsplittable ->
                  # Every cell on the path is a 1x1 singleton; check exact singleton concretely.
                  singleton = Enum.map(start_cell, fn {lo, _} -> lo end)

                  case simulate_concrete(host, pol, singleton, host.horizon) do
                    {:fail, fail_step, fail_coords} ->
                      {:real_cex,
                       %{
                         start: singleton,
                         fail_step: fail_step,
                         fail_coords: fail_coords,
                         splits: splits,
                         path_len: length(path),
                         fuel_left: fuel
                       }}

                    {:ok, _} ->
                      {:budget_exhausted,
                       %{splits: splits, leaves: map_size(leaves), fuel_left: fuel}}
                  end

                {target_id, dim, lo, hi} ->
                  cut = div(lo + hi, 2) + 1
                  b = Map.fetch!(leaves, target_id)
                  bl = List.replace_at(b, dim, {lo, cut - 1})
                  br = List.replace_at(b, dim, {cut, hi})
                  id_l = next_id
                  id_r = next_id + 1
                  tree2 = replace_leaf(tree, target_id, dim, cut, id_l, id_r, bl, br)

                  cache2 =
                    cache
                    |> Map.delete(target_id)
                    |> Map.put(id_l, compute_next_boxes(host, pol, bl))
                    |> Map.put(id_r, compute_next_boxes(host, pol, br))

                  next_fuel = if fuel == :infinity, do: :infinity, else: fuel - 1

                  cegar_loop(
                    host,
                    pol,
                    tree2,
                    next_id + 2,
                    cache2,
                    splits + 1,
                    max_splits,
                    next_fuel
                  )
              end
            end
        end
    end
  end

  defp compute_next_boxes(host, pol, box) do
    policy_branches(pol, [box])
    |> Enum.map(fn {tb, act} -> host.step_box.(tb, act) end)
  end

  defp bfs_reachable(tree, _leaves, cache, safe_box, init_ids) do
    queue = :queue.from_list(init_ids)
    seen = MapSet.new(init_ids)
    bfs_loop(tree, cache, safe_box, queue, seen, %{})
  end

  defp bfs_loop(tree, cache, safe_box, queue, seen, parents) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:safe, seen}

      {{:value, u}, rest} ->
        nbs = Map.fetch!(cache, u)

        if Enum.any?(nbs, fn nb -> not box_sub?(nb, safe_box) end) do
          {:unsafe, u, parents}
        else
          {queue2, seen2, parents2} =
            Enum.reduce(nbs, {rest, seen, parents}, fn nb, acc ->
              ids = query_ids(tree, nb, [])

              Enum.reduce(ids, acc, fn v, {q, s, p} ->
                if MapSet.member?(s, v) do
                  {q, s, p}
                else
                  {:queue.in(v, q), MapSet.put(s, v), Map.put(p, v, u)}
                end
              end)
            end)

          bfs_loop(tree, cache, safe_box, queue2, seen2, parents2)
        end
    end
  end

  defp check_concrete_cex(_host, _pol, nil, _steps), do: :spurious

  defp check_concrete_cex(host, pol, region, steps) do
    samples = sample_box_points(region, 9)
    sim_steps = min(host.horizon, steps)

    Enum.find_value(samples, :spurious, fn coords ->
      case simulate_concrete(host, pol, coords, sim_steps) do
        {:fail, fail_step, fail_coords} ->
          {:real_cex, %{start: coords, fail_step: fail_step, fail_coords: fail_coords}}

        {:ok, _} ->
          nil
      end
    end)
  end

  @doc """
  Deterministic sample points (center + corners) inside a box.
  """
  @spec sample_box_points(box(), pos_integer()) :: [[non_neg_integer()]]
  def sample_box_points(box, max_points \\ 17) do
    center = Enum.map(box, fn {lo, hi} -> div(lo + hi, 2) end)
    lo_pt = Enum.map(box, fn {lo, _} -> lo end)
    hi_pt = Enum.map(box, fn {_, hi} -> hi end)

    corners =
      if length(box) <= 4 do
        box_corners(box)
      else
        [lo_pt, hi_pt]
      end

    ([center, lo_pt, hi_pt] ++ corners)
    |> Enum.uniq()
    |> Enum.take(max_points)
  end

  defp box_corners([]), do: [[]]

  defp box_corners([{lo, hi} | rest]) do
    tail = box_corners(rest)
    vals = if lo == hi, do: [lo], else: [lo, hi]
    for v <- vals, t <- tail, do: [v | t]
  end

  defp pick_split_target(path, leaves) do
    # Prefer the widest cell along the counterexample path; break ties toward
    # the earlier (closer to init) cell on the path so spurious widening is
    # eliminated near its source.
    candidates =
      path
      |> Enum.reverse()
      |> Enum.with_index()
      |> Enum.map(fn {id, pos} ->
        b = Map.fetch!(leaves, id)

        {{lo, hi}, dim} =
          b
          |> Enum.with_index()
          |> Enum.max_by(fn {{l, h}, _d} -> h - l end)

        {id, dim, lo, hi, hi - lo, pos}
      end)

    {id, dim, lo, hi, width, _pos} =
      Enum.max_by(candidates, fn {_id, _dim, _lo, _hi, w, pos} -> {w, -pos} end)

    if width == 0, do: :unsplittable, else: {id, dim, lo, hi}
  end

  defp reconstruct_path(id, parents) do
    Stream.unfold(id, fn
      nil -> nil
      cur -> {cur, Map.get(parents, cur)}
    end)
    |> Enum.to_list()
  end

  defp collect_id_leaves(:fail, acc), do: acc
  defp collect_id_leaves({:leaf, id, box}, acc), do: Map.put(acc, id, box)

  defp collect_id_leaves({:split, _d, _c, l, r}, acc) do
    collect_id_leaves(r, collect_id_leaves(l, acc))
  end

  defp query_ids(:fail, _qbox, acc), do: acc
  defp query_ids({:leaf, id, _box}, _qbox, acc), do: [id | acc]

  defp query_ids({:split, dim, cut, l, r}, qbox, acc) do
    {lo, hi} = Enum.at(qbox, dim)
    acc = if lo < cut, do: query_ids(l, qbox, acc), else: acc
    if hi >= cut, do: query_ids(r, qbox, acc), else: acc
  end

  defp replace_leaf(:fail, _id, _dim, _cut, _id_l, _id_r, _bl, _br), do: :fail

  defp replace_leaf({:leaf, id, _box}, id, dim, cut, id_l, id_r, bl, br) do
    {:split, dim, cut, {:leaf, id_l, bl}, {:leaf, id_r, br}}
  end

  defp replace_leaf({:leaf, _, _} = leaf, _id, _dim, _cut, _id_l, _id_r, _bl, _br), do: leaf

  defp replace_leaf({:split, d, c, l, r}, id, dim, cut, id_l, id_r, bl, br) do
    {:split, d, c, replace_leaf(l, id, dim, cut, id_l, id_r, bl, br),
     replace_leaf(r, id, dim, cut, id_l, id_r, bl, br)}
  end

  defp prune_tree({:leaf, id, box}, seen) do
    if MapSet.member?(seen, id), do: {:leaf, box}, else: :fail
  end

  defp prune_tree({:split, d, c, l, r}, seen) do
    nl = prune_tree(l, seen)
    nr = prune_tree(r, seen)
    if nl == :fail and nr == :fail, do: :fail, else: {:split, d, c, nl, nr}
  end

  @doc false
  def in_tree?(:fail, _coords), do: false
  def in_tree?({:leaf, box}, coords), do: point_in_box?(coords, box)
  def in_tree?({:leaf, box, _pot}, coords), do: point_in_box?(coords, box)

  def in_tree?({:split, dim, cut, l, r}, coords) do
    if Enum.at(coords, dim) < cut, do: in_tree?(l, coords), else: in_tree?(r, coords)
  end

  # Collect one concrete witness coordinate vector in `tree` for each action
  # reachable by `pol`, plus one concrete coordinate vector outside `tree`
  # for CSH-RL `embed` and `abs-section`
  # (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
  #
  # Samples inside each tightened branch box from `policy_branches(pol, [box])`
  # (not just untightened leaf corners/centers) and runs a sound branch-and-bound
  # box bisection search for any remaining action with a non-empty tightened
  # branch box, so interior-only action witnesses are found reliably.
  defp collect_witnesses(host, pol, tree) do
    boxes = collect_pruned_boxes(tree, [])

    branch_boxes_by_action =
      Enum.reduce(boxes, %{}, fn box, acc ->
        Enum.reduce(policy_branches(pol, [box]), acc, fn {tb, act}, m ->
          Map.update(m, act, [tb], &[tb | &1])
        end)
      end)

    target_actions =
      host.actions
      |> Enum.filter(&Map.has_key?(branch_boxes_by_action, &1))

    # Pass 1: fast sampling inside each tightened branch box (center, corners,
    # clamped bias point, and +/- 1 neighbors of center).
    witnesses =
      Enum.reduce(target_actions, %{}, fn act, acc ->
        if Map.has_key?(acc, act) do
          acc
        else
          tbs = Map.fetch!(branch_boxes_by_action, act) |> Enum.reverse()

          Enum.reduce_while(tbs, acc, fn tb, m ->
            m2 = scan_points_for_witnesses(host, pol, tree, tb, m)
            if Map.has_key?(m2, act), do: {:halt, m2}, else: {:cont, m2}
          end)
        end
      end)

    # Pass 2: sound branch-and-bound bisection search for any action that still
    # has non-empty tightened branch boxes but was missed by fast sampling
    # (for example, an interior diagonal slice where corners/center miss).
    witnesses =
      Enum.reduce(target_actions, witnesses, fn act, acc ->
        if Map.has_key?(acc, act) do
          acc
        else
          tbs = Map.fetch!(branch_boxes_by_action, act) |> Enum.reverse()

          case search_branch_witness(host, pol, tree, tbs, act) do
            {:ok, coords} -> Map.put(acc, act, coords)
            nil -> acc
          end
        end
      end)

    out_witness = find_out_witness(host, tree)
    {witnesses, out_witness}
  end

  defp scan_points_for_witnesses(host, pol, tree, box, acc) do
    pts = branch_sample_points(box, host.bias)

    Enum.reduce(pts, acc, fn coords, m ->
      if valid_in_tree_point?(host, tree, coords) do
        act = eval_policy(pol, coords)
        Map.put_new(m, act, coords)
      else
        m
      end
    end)
  end

  defp find_point_for_action(host, pol, tree, box, target_act) do
    pts = branch_sample_points(box, host.bias)

    Enum.find_value(pts, :none, fn coords ->
      if valid_in_tree_point?(host, tree, coords) and eval_policy(pol, coords) == target_act do
        {:ok, coords}
      else
        nil
      end
    end)
  end

  defp valid_in_tree_point?(host, tree, coords) do
    in_tree?(tree, coords) and host.get_coords.(host.mk_state.(coords)) == coords
  end

  defp branch_sample_points(box, bias) do
    base = sample_box_points(box, 17)
    center = Enum.map(box, fn {lo, hi} -> div(lo + hi, 2) end)
    clamped_bias = Enum.map(box, fn {lo, hi} -> min(max(bias, lo), hi) end)

    neighbors =
      box
      |> Enum.with_index()
      |> Enum.flat_map(fn {{lo, hi}, d} ->
        c = Enum.at(center, d)
        lo_n = if c > lo, do: [List.replace_at(center, d, c - 1)], else: []
        hi_n = if c < hi, do: [List.replace_at(center, d, c + 1)], else: []
        lo_n ++ hi_n
      end)

    (base ++ [clamped_bias] ++ neighbors)
    |> Enum.uniq()
  end

  defp search_branch_witness(host, pol, tree, init_boxes, target_act, budget \\ 2048) do
    queue = :queue.from_list(init_boxes)
    bfs_branch_witness(host, pol, tree, target_act, queue, budget)
  end

  defp bfs_branch_witness(_host, _pol, _tree, _target_act, _queue, 0), do: nil

  defp bfs_branch_witness(host, pol, tree, target_act, queue, budget) do
    case :queue.out(queue) do
      {:empty, _} ->
        nil

      {{:value, sub}, rest} ->
        case find_point_for_action(host, pol, tree, sub, target_act) do
          {:ok, coords} ->
            {:ok, coords}

          :none ->
            case widest_splittable_dim(sub) do
              :singleton ->
                bfs_branch_witness(host, pol, tree, target_act, rest, budget - 1)

              {dim, lo, hi} ->
                mid = div(lo + hi, 2)
                left = List.replace_at(sub, dim, {lo, mid})
                right = List.replace_at(sub, dim, {mid + 1, hi})

                children =
                  for ch <- [left, right],
                      {tb, a} <- policy_branches(pol, [ch]),
                      a == target_act do
                    tb
                  end

                queue2 = Enum.reduce(children, rest, &:queue.in/2)
                bfs_branch_witness(host, pol, tree, target_act, queue2, budget - 1)
            end
        end
    end
  end

  defp widest_splittable_dim(box) do
    {{lo, hi}, dim} =
      box
      |> Enum.with_index()
      |> Enum.max_by(fn {{l, h}, _d} -> h - l end)

    if hi > lo, do: {dim, lo, hi}, else: :singleton
  end

  defp find_out_witness(host, tree) do
    # Prefer coordinates just outside `safe_box` (so they stay well inside any
    # fixed-point signed encoding bounds while guaranteed outside `tree`).
    center = Enum.map(host.safe_box, fn {lo, hi} -> div(lo + hi, 2) end)

    per_dim_hi =
      host.safe_box
      |> Enum.with_index()
      |> Enum.map(fn {{_lo, hi}, d} -> List.replace_at(center, d, hi + 1) end)

    per_dim_lo =
      host.safe_box
      |> Enum.with_index()
      |> Enum.flat_map(fn {{lo, _hi}, d} ->
        if lo > 0, do: [List.replace_at(center, d, lo - 1)], else: []
      end)

    candidates =
      ([
         Enum.map(host.safe_box, fn {_lo, hi} -> hi + 1 end),
         Enum.map(host.safe_box, fn {lo, _hi} -> max(lo - 1, 0) end),
         List.duplicate(0, host.num_dims),
         Enum.map(host.safe_box, fn {_lo, hi} -> hi + 10 end)
       ] ++ per_dim_hi ++ per_dim_lo)
      |> Enum.uniq()

    Enum.find(candidates, fn coords ->
      coords_back = host.get_coords.(host.mk_state.(coords))
      not in_tree?(tree, coords_back) and coords_back == coords
    end) ||
      Enum.find(candidates, fn coords ->
        coords_back = host.get_coords.(host.mk_state.(coords))
        not in_tree?(tree, coords_back)
      end)
  end

  @doc false
  def collect_pruned_boxes(:fail, acc), do: acc
  def collect_pruned_boxes({:leaf, box}, acc), do: [box | acc]
  def collect_pruned_boxes({:leaf, box, _pot}, acc), do: [box | acc]

  def collect_pruned_boxes({:split, _d, _c, l, r}, acc) do
    collect_pruned_boxes(r, collect_pruned_boxes(l, acc))
  end

  @doc """
  Run concrete simulation of `policy_prog` on a graded environment from
  `start_coords` starting at `start_phi` for `steps` steps.
  Checks `safe_box` at every step and checks whether the steady-state tail
  average reward meets `target_rate_num / target_rate_den`.
  """
  @spec simulate_graded(
          map(),
          policy_prog(),
          [non_neg_integer()],
          non_neg_integer(),
          non_neg_integer()
        ) ::
          {:ok, non_neg_integer(), non_neg_integer(), non_neg_integer()}
          | {:fail_safe, non_neg_integer(), [non_neg_integer()]}
          | {:fail_rate, non_neg_integer(), non_neg_integer(), [non_neg_integer()]}
  def simulate_graded(host, pol, start_coords, steps, start_phi \\ 0) do
    period = policy_period(pol)

    tail_len =
      if steps >= 4 * period do
        periods_in_tail = max(2, div(div(steps, 4), period))
        periods_in_tail * period
      else
        if steps >= period, do: div(steps, period) * period, else: max(steps, 1)
      end

    tail_start = max(steps - tail_len, 0)
    s0 = host.mk_state.(start_coords)

    sim_graded_loop(
      host,
      pol,
      period,
      s0,
      start_coords,
      start_phi,
      0,
      steps,
      tail_start,
      0,
      0
    )
  end

  defp sim_graded_loop(
         host,
         _pol,
         _period,
         _s,
         coords,
         _phi,
         step,
         max_steps,
         tail_start,
         total_rew,
         tail_rew
       )
       when step >= max_steps do
    tail_n = max(max_steps - tail_start, 1)

    if tail_rew * host.target_rate_den < tail_n * host.target_rate_num do
      {:fail_rate, tail_rew, tail_n, coords}
    else
      {:ok, total_rew, tail_rew, tail_n}
    end
  end

  defp sim_graded_loop(
         host,
         pol,
         period,
         s,
         coords,
         phi,
         step,
         max_steps,
         tail_start,
         total_rew,
         tail_rew
       ) do
    if not point_in_box?(coords, host.safe_box) do
      {:fail_safe, step, coords}
    else
      act = eval_policy_at(pol, phi, coords)
      {s_next, rew} = host.step.(s, act)
      next_coords = host.get_coords.(s_next)

      if not point_in_box?(next_coords, host.safe_box) do
        {:fail_safe, step + 1, next_coords}
      else
        nxt_phi = rem(phi + 1, period)
        tail_rew2 = if step >= tail_start, do: tail_rew + rew, else: tail_rew

        sim_graded_loop(
          host,
          pol,
          period,
          s_next,
          next_coords,
          nxt_phi,
          step + 1,
          max_steps,
          tail_start,
          total_rew + rew,
          tail_rew2
        )
      end
    end
  end

  @doc """
  Run graded average-reward CEGAR with per-phase KD-trees and exact integer
  Bellman-Ford potentials (`q * rlo + pot(v) >= p + pot(u)`) to certify
  safety and an asymptotic average-reward lower bound `>= p / q` from every
  start in `host.init_box`.
  """
  @spec verify_graded(map(), policy_prog(), keyword()) ::
          {:safe, map()}
          | {:real_cex, map()}
          | {:budget_exhausted, map()}
          | {:out_of_fuel, map()}
  def verify_graded(host, pol, opts \\ []) do
    max_splits = Keyword.get(opts, :max_splits, 500)
    fuel = Keyword.get(opts, :fuel, :infinity)
    emp_rate_num = Keyword.get(opts, :emp_rate_num)
    max_refine_leaves = Keyword.get(opts, :max_refine_leaves, 480)
    period = policy_period(pol)
    p = host.target_rate_num
    q = host.target_rate_den

    if not box_sub?(host.init_box, host.safe_box) do
      bad_start =
        Enum.zip(host.init_box, host.safe_box)
        |> Enum.map(fn {{lo, hi}, {slo, shi}} ->
          cond do
            lo < slo -> lo
            hi > shi -> hi
            true -> div(lo + hi, 2)
          end
        end)

      {:real_cex,
       %{
         start: bad_start,
         fail_step: 0,
         fail_coords: bad_start,
         splits: 0,
         path_len: 1,
         fuel_left: fuel
       }}
    else
      {trees, next_id} = init_graded_trees(host, pol, period)
      cache = build_graded_cache(host, pol, period, trees)

      case graded_cegar_loop(
             host,
             pol,
             period,
             p,
             q,
             trees,
             next_id,
             cache,
             0,
             max_splits,
             fuel,
             :infinity
           ) do
        {:certified_raw, raw} ->
          best_raw =
            if host.mode == :graded and is_integer(emp_rate_num) and
                 raw.best_p < emp_rate_num do
              refine_certified_rate(
                host,
                pol,
                period,
                q,
                emp_rate_num,
                max_refine_leaves,
                max_splits,
                raw,
                3
              )
            else
              raw
            end

          finalize_graded_result(host, pol, period, q, best_raw)

        other ->
          other
      end
    end
  end

  defp finalize_graded_result(host, pol, period, q, raw) do
    phi_max = raw.best_pots |> Map.values() |> Enum.max(fn -> 0 end)

    pruned_trees =
      Map.new(0..(period - 1), fn phi ->
        {phi, prune_pot_tree(Map.fetch!(raw.trees, phi), phi, raw.seen_nodes, raw.best_pots)}
      end)

    {witnesses, out_witness} =
      collect_graded_witnesses(host, pol, period, pruned_trees)

    {:safe,
     %{
       trees: pruned_trees,
       period: period,
       cert_rate_num: raw.best_p,
       cert_rate_den: q,
       phi_max: phi_max,
       total_leaves: count_all_leaves(raw.leaves_by_phi),
       reachable_leaves: MapSet.size(raw.seen_nodes),
       splits: raw.splits,
       witnesses: witnesses,
       out_witness: out_witness,
       fuel_left: raw.fuel
     }}
  end

  defp refine_certified_rate(_host, _pol, _period, _q, _emp_p, _max_leaves, _max_splits, raw, 0),
    do: raw

  defp refine_certified_rate(host, pol, period, q, emp_p, max_leaves, max_splits, raw, rounds) do
    gap = emp_p - raw.best_p
    cur_leaves = MapSet.size(raw.seen_nodes)

    cond do
      gap <= 20 or cur_leaves >= max_leaves or raw.splits >= max_splits ->
        raw

      true ->
        goal_p = raw.best_p + max(1, div(gap * 2, 3))
        refine_host = %{host | target_rate_num: goal_p}

        case graded_cegar_loop(
               refine_host,
               pol,
               period,
               goal_p,
               q,
               raw.trees,
               raw.next_id,
               raw.cache,
               raw.splits,
               max_splits,
               raw.fuel,
               max_leaves
             ) do
          {:certified_raw, raw2} when raw2.best_p > raw.best_p ->
            refine_certified_rate(
              host,
              pol,
              period,
              q,
              emp_p,
              max_leaves,
              max_splits,
              raw2,
              rounds - 1
            )

          _ ->
            # Try a gentler midpoint target once if the aggressive target overshot.
            mid_p = raw.best_p + max(1, div(gap, 3))

            if mid_p > raw.best_p and mid_p < goal_p do
              mid_host = %{host | target_rate_num: mid_p}

              case graded_cegar_loop(
                     mid_host,
                     pol,
                     period,
                     mid_p,
                     q,
                     raw.trees,
                     raw.next_id,
                     raw.cache,
                     raw.splits,
                     max_splits,
                     raw.fuel,
                     max_leaves
                   ) do
                {:certified_raw, raw2} when raw2.best_p > raw.best_p ->
                  raw2

                _ ->
                  raw
              end
            else
              raw
            end
        end
    end
  end

  # Forward-tube discovery from `init_box` followed by minimal separating
  # KD-tree construction per phase. Falls back cleanly to a single `safe_box`
  # leaf per phase if the forward tube leaves `safe_box` or fails to close.
  defp init_graded_trees(host, pol, period) do
    case discover_forward_tube(host, pol, period) do
      {:ok, targets_by_phi} ->
        Enum.reduce(0..(period - 1), {%{}, 0}, fn phi, {acc_trees, nid} ->
          targets = Map.get(targets_by_phi, phi, [])

          {tree, nid2} =
            if targets == [] do
              {:fail, nid}
            else
              build_min_kd(host.safe_box, targets, nid)
            end

          {Map.put(acc_trees, phi, tree), nid2}
        end)

      :fallback ->
        trees = Map.new(0..(period - 1), fn phi -> {phi, {:leaf, phi, host.safe_box}} end)
        {trees, period}
    end
  end

  defp discover_forward_tube(host, pol, period) do
    max_periods = max(5, div(64 + period - 1, period))
    total_steps = min(max_periods * period, host.horizon)

    case roll_box_tube(host, pol, period, host.init_box, 0, total_steps, []) do
      {:ok, boxes_list} ->
        num_full_periods = div(length(boxes_list), period)

        if num_full_periods < 2 do
          :fallback
        else
          # Pick the last full period as seed for the closed periodic hull C[0..P-1].
          last_k = num_full_periods - 1

          seed_c =
            Map.new(0..(period - 1), fn phi ->
              {_t, ^phi, b} = Enum.at(boxes_list, last_k * period + phi)
              {phi, b}
            end)

          case close_periodic_hull(host, pol, period, seed_c, 16) do
            {:ok, c_map} ->
              # Keep transient prefix boxes only up to first entry into C[phi].
              prefix =
                Enum.take_while(boxes_list, fn {_t, phi, b} ->
                  not box_sub?(b, Map.fetch!(c_map, phi))
                end)

              targets_by_phi =
                Enum.reduce(0..(period - 1), %{}, fn phi, acc ->
                  trans =
                    prefix
                    |> Enum.filter(fn {_t, ph, _b} -> ph == phi end)
                    |> Enum.map(fn {_t, _ph, b} -> b end)
                    |> Enum.reject(&box_sub?(&1, Map.fetch!(c_map, phi)))
                    |> Enum.uniq()

                  # Put the steady-state cycle box C[phi] first so build_min_kd
                  # carves it out cleanly as an intact leaf.
                  Map.put(acc, phi, [Map.fetch!(c_map, phi) | trans])
                end)

              {:ok, targets_by_phi}

            :fail ->
              :fallback
          end
        end

      :unsafe ->
        :fallback
    end
  end

  defp roll_box_tube(_host, _pol, _period, _b, step, max_steps, acc) when step >= max_steps do
    {:ok, Enum.reverse(acc)}
  end

  defp roll_box_tube(host, pol, period, b, step, max_steps, acc) do
    phi = rem(step, period)
    branches = policy_branches_at(pol, phi, [b])

    imgs =
      Enum.map(branches, fn {tb, act} -> host.step_box.(tb, act) end)

    imgs = if host.has_step_box_moves, do: imgs, else: [b | imgs]

    if imgs == [] or Enum.any?(imgs, &(not box_sub?(&1, host.safe_box))) do
      :unsafe
    else
      nb = box_hull_many(imgs)
      roll_box_tube(host, pol, period, nb, step + 1, max_steps, [{step, phi, b} | acc])
    end
  end

  defp close_periodic_hull(_host, _pol, _period, _c_map, 0), do: :fail

  defp close_periodic_hull(host, pol, period, c_map, iters) do
    res =
      Enum.reduce_while(0..(period - 1), {:ok, c_map, false}, fn phi, {:ok, cur, changed} ->
        b = Map.fetch!(cur, phi)
        branches = policy_branches_at(pol, phi, [b])
        imgs = Enum.map(branches, fn {tb, act} -> host.step_box.(tb, act) end)
        imgs = if host.has_step_box_moves, do: imgs, else: [b | imgs]

        if imgs == [] or Enum.any?(imgs, &(not box_sub?(&1, host.safe_box))) do
          {:halt, :fail}
        else
          nb = box_hull_many(imgs)
          nxt_phi = rem(phi + 1, period)
          old_nxt = Map.fetch!(cur, nxt_phi)

          if box_sub?(nb, old_nxt) do
            {:cont, {:ok, cur, changed}}
          else
            hull = box_hull(old_nxt, nb)

            if box_sub?(hull, host.safe_box) do
              {:cont, {:ok, Map.put(cur, nxt_phi, hull), true}}
            else
              {:halt, :fail}
            end
          end
        end
      end)

    case res do
      :fail -> :fail
      {:ok, cur, false} -> {:ok, cur}
      {:ok, cur, true} -> close_periodic_hull(host, pol, period, cur, iters - 1)
    end
  end

  # Minimal separating KD-tree carving out `targets` inside `box` and pruning
  # all empty exterior regions directly to `:fail`.
  defp build_min_kd(_box, [], next_id), do: {:fail, next_id}

  defp build_min_kd(box, targets, next_id) do
    clipped =
      targets
      |> Enum.map(&intersect_boxes(box, &1))
      |> Enum.reject(&is_nil/1)
      |> Enum.uniq()

    cond do
      clipped == [] ->
        {:fail, next_id}

      # If the primary target (e.g. steady-state box C[phi]) equals `box`, or
      # there is a single target covering `box`, emit a single leaf immediately.
      length(clipped) == 1 and hd(clipped) == box ->
        {{:leaf, next_id, box}, next_id + 1}

      true ->
        case pick_kd_face_cut(box, clipped) do
          nil ->
            {{:leaf, next_id, box}, next_id + 1}

          {dim, cut} ->
            {lo, hi} = Enum.at(box, dim)
            bl = List.replace_at(box, dim, {lo, cut - 1})
            br = List.replace_at(box, dim, {cut, hi})
            {tl, nid1} = build_min_kd(bl, clipped, next_id)
            {tr, nid2} = build_min_kd(br, clipped, nid1)

            if tl == :fail and tr == :fail do
              {:fail, nid2}
            else
              {{:split, dim, cut, tl, tr}, nid2}
            end
        end
    end
  end

  # Prefer cuts that:
  #   1. Trim completely empty exterior outside the bounding hull of all targets.
  #   2. Cleanly separate targets into disjoint groups (zero targets straddling the cut).
  #   3. Carve along the faces of the first target (steady-state cycle box C[phi])
  #      so C[phi] becomes an exact unmerged leaf.
  defp pick_kd_face_cut(box, targets) do
    hull = box_hull_many(targets)
    num_dims = length(box)

    exterior_cut =
      Enum.find_value(0..(num_dims - 1), fn d ->
        {blo, bhi} = Enum.at(box, d)
        {hlo, hhi} = Enum.at(hull, d)

        cond do
          hlo > blo -> {d, hlo}
          hhi < bhi -> {d, hhi + 1}
          true -> nil
        end
      end)

    if exterior_cut do
      exterior_cut
    else
      # Collect all candidate interior face cuts from targets.
      candidates =
        targets
        |> Enum.with_index()
        |> Enum.flat_map(fn {t, idx} ->
          Enum.flat_map(0..(num_dims - 1), fn d ->
            {blo, bhi} = Enum.at(box, d)
            {tlo, thi} = Enum.at(t, d)
            c1 = if tlo > blo and tlo <= bhi, do: [{d, tlo, idx == 0}], else: []
            c2 = if thi >= blo and thi < bhi, do: [{d, thi + 1, idx == 0}], else: []
            c1 ++ c2
          end)
        end)
        |> Enum.uniq_by(fn {d, c, _p} -> {d, c} end)

      case candidates do
        [] ->
          nil

        _ ->
          {best_d, best_c, _} =
            Enum.min_by(candidates, fn {d, cut, is_primary} ->
              straddle =
                Enum.count(targets, fn t ->
                  {tlo, thi} = Enum.at(t, d)
                  tlo < cut and thi >= cut
                end)

              left_cnt =
                Enum.count(targets, fn t -> elem(Enum.at(t, d), 0) < cut end)

              right_cnt =
                Enum.count(targets, fn t -> elem(Enum.at(t, d), 1) >= cut end)

              # Clean separation first (straddle == 0 and both sides non-empty),
              # then primary target face cuts, then minimal straddling & balanced split.
              clean_sep = if straddle == 0 and left_cnt > 0 and right_cnt > 0, do: 0, else: 1
              primary_rank = if is_primary, do: 0, else: 1
              {clean_sep, primary_rank, straddle, abs(left_cnt - right_cnt), d, cut}
            end)

          {best_d, best_c}
      end
    end
  end

  defp build_graded_cache(host, pol, period, trees) do
    Enum.reduce(0..(period - 1), %{}, fn phi, acc ->
      leaves = collect_id_leaves(Map.fetch!(trees, phi), %{})

      Enum.reduce(leaves, acc, fn {lid, box}, m ->
        Map.put(m, {phi, lid}, compute_graded_branches(host, pol, phi, box))
      end)
    end)
  end

  defp compute_graded_branches(host, pol, phi, box) do
    policy_branches_at(pol, phi, [box])
    |> Enum.map(fn {tb, act} ->
      nb = host.step_box.(tb, act)
      rlo = host.reward_box_lo.(tb, act)
      %{tb: tb, act: act, nb: nb, rlo: rlo}
    end)
  end

  defp graded_cegar_loop(
         _host,
         _pol,
         _period,
         _p,
         _q,
         _trees,
         _nid,
         _cache,
         splits,
         _max,
         0,
         _max_leaves
       ) do
    {:out_of_fuel, %{splits: splits}}
  end

  defp graded_cegar_loop(
         host,
         pol,
         period,
         p,
         q,
         trees,
         next_id,
         cache,
         splits,
         max_splits,
         fuel,
         max_leaves
       ) do
    leaves_by_phi =
      Map.new(0..(period - 1), fn phi ->
        {phi, collect_id_leaves(Map.fetch!(trees, phi), %{})}
      end)

    init_nodes =
      query_ids(Map.fetch!(trees, 0), host.init_box, [])
      |> Enum.uniq()
      |> Enum.map(fn lid -> {0, lid} end)

    case bfs_graded_graph(host, period, trees, leaves_by_phi, cache, init_nodes) do
      {:uncovered, _bad_node} ->
        # Fallback to full safe_box trees if an uncovered image occurred.
        fb_trees = Map.new(0..(period - 1), fn phi -> {phi, {:leaf, phi, host.safe_box}} end)
        fb_cache = build_graded_cache(host, pol, period, fb_trees)

        graded_cegar_loop(
          host,
          pol,
          period,
          p,
          q,
          fb_trees,
          period,
          fb_cache,
          splits,
          max_splits,
          fuel,
          max_leaves
        )

      {:unsafe, bad_node, parents} ->
        path = reconstruct_path(bad_node, parents)
        start_node = List.last(path)
        {s_phi, s_lid} = start_node
        start_cell = Map.fetch!(Map.fetch!(leaves_by_phi, s_phi), s_lid)
        cex_region = intersect_boxes(start_cell, host.init_box)

        case check_graded_concrete_cex(host, pol, cex_region, max(length(path) + 2 * period, 128)) do
          {:real_cex, detail} ->
            {:real_cex,
             Map.merge(detail, %{splits: splits, path_len: length(path), fuel_left: fuel})}

          :spurious ->
            if splits >= max_splits do
              {:budget_exhausted,
               %{splits: splits, leaves: count_all_leaves(leaves_by_phi), fuel_left: fuel}}
            else
              case pick_graded_path_split(path, leaves_by_phi) do
                :unsplittable ->
                  {:budget_exhausted,
                   %{splits: splits, leaves: count_all_leaves(leaves_by_phi), fuel_left: fuel}}

                {{phi, tid}, dim, cut} ->
                  {trees2, next_id2, cache2} =
                    apply_graded_split(
                      host,
                      pol,
                      trees,
                      leaves_by_phi,
                      cache,
                      next_id,
                      {phi, tid},
                      dim,
                      cut
                    )

                  next_fuel = if fuel == :infinity, do: :infinity, else: fuel - 1

                  graded_cegar_loop(
                    host,
                    pol,
                    period,
                    p,
                    q,
                    trees2,
                    next_id2,
                    cache2,
                    splits + 1,
                    max_splits,
                    next_fuel,
                    max_leaves
                  )
              end
            end
        end

      {:graph, seen_nodes, edges} ->
        if max_leaves != :infinity and MapSet.size(seen_nodes) > max_leaves do
          {:budget_exhausted, %{splits: splits, leaves: MapSet.size(seen_nodes), fuel_left: fuel}}
        else
          nodes_list = MapSet.to_list(seen_nodes)

          case bellman_ford_potentials(nodes_list, edges, p, q) do
            {:ok, base_pots} ->
              {best_p, best_pots} = tighten_certified_rate(nodes_list, edges, p, q, base_pots)

              {:certified_raw,
               %{
                 best_p: best_p,
                 best_pots: best_pots,
                 trees: trees,
                 next_id: next_id,
                 cache: cache,
                 seen_nodes: seen_nodes,
                 leaves_by_phi: leaves_by_phi,
                 splits: splits,
                 fuel: fuel
               }}

            {:bad_cycle, cycle_nodes} ->
              # Concretize on init_box and on the cycle cells themselves.
              case check_cycle_concrete_cex(host, pol, cycle_nodes, leaves_by_phi) do
                {:real_cex, detail} ->
                  {:real_cex,
                   Map.merge(detail, %{
                     splits: splits,
                     path_len: length(cycle_nodes),
                     fuel_left: fuel
                   })}

                :spurious ->
                  case pick_cycle_refinement(
                         host,
                         pol,
                         cycle_nodes,
                         leaves_by_phi,
                         cache,
                         max_splits - splits
                       ) do
                    :unsplittable ->
                      {:budget_exhausted,
                       %{splits: splits, leaves: count_all_leaves(leaves_by_phi), fuel_left: fuel}}

                    :budget ->
                      {:budget_exhausted,
                       %{splits: splits, leaves: count_all_leaves(leaves_by_phi), fuel_left: fuel}}

                    {:sync_split, targets, dim, cut} ->
                      step_count = length(targets)

                      cond do
                        fuel != :infinity and fuel < step_count ->
                          {:out_of_fuel, %{splits: splits}}

                        max_leaves != :infinity and
                            MapSet.size(seen_nodes) + step_count > max_leaves ->
                          {:budget_exhausted,
                           %{splits: splits, leaves: MapSet.size(seen_nodes), fuel_left: fuel}}

                        true ->
                          {trees2, next_id2, cache2} =
                            Enum.reduce(targets, {trees, next_id, cache}, fn node,
                                                                             {ts, nid, ch} ->
                              apply_graded_split(
                                host,
                                pol,
                                ts,
                                leaves_by_phi,
                                ch,
                                nid,
                                node,
                                dim,
                                cut
                              )
                            end)

                          next_fuel = if fuel == :infinity, do: :infinity, else: fuel - step_count

                          graded_cegar_loop(
                            host,
                            pol,
                            period,
                            p,
                            q,
                            trees2,
                            next_id2,
                            cache2,
                            splits + step_count,
                            max_splits,
                            next_fuel,
                            max_leaves
                          )
                      end

                    {:single_split, node, dim, cut} ->
                      if max_leaves != :infinity and MapSet.size(seen_nodes) + 1 > max_leaves do
                        {:budget_exhausted,
                         %{splits: splits, leaves: MapSet.size(seen_nodes), fuel_left: fuel}}
                      else
                        {trees2, next_id2, cache2} =
                          apply_graded_split(
                            host,
                            pol,
                            trees,
                            leaves_by_phi,
                            cache,
                            next_id,
                            node,
                            dim,
                            cut
                          )

                        next_fuel = if fuel == :infinity, do: :infinity, else: fuel - 1

                        graded_cegar_loop(
                          host,
                          pol,
                          period,
                          p,
                          q,
                          trees2,
                          next_id2,
                          cache2,
                          splits + 1,
                          max_splits,
                          next_fuel,
                          max_leaves
                        )
                      end
                  end
              end
          end
        end
    end
  end

  defp bfs_graded_graph(host, period, trees, leaves_by_phi, cache, init_nodes) do
    if not box_covered_in_tree?(host.init_box, Map.fetch!(trees, 0)) do
      {:uncovered, :init}
    else
      queue = :queue.from_list(init_nodes)
      seen = MapSet.new(init_nodes)
      bfs_graded_loop(host, period, trees, leaves_by_phi, cache, queue, seen, %{}, [])
    end
  end

  defp bfs_graded_loop(host, period, trees, leaves, cache, queue, seen, parents, edges) do
    case :queue.out(queue) do
      {:empty, _} ->
        {:graph, seen, edges}

      {{:value, {phi, lid} = u}, rest} ->
        branches = Map.fetch!(cache, u)
        nxt_phi = rem(phi + 1, period)
        nxt_tree = Map.fetch!(trees, nxt_phi)
        cell_box = Map.fetch!(Map.fetch!(leaves, phi), lid)

        unsafe? = Enum.any?(branches, fn %{nb: nb} -> not box_sub?(nb, host.safe_box) end)

        if unsafe? do
          {:unsafe, u, parents}
        else
          # Collect all target boxes (step-box images, plus cell_box if stayed is possible).
          branch_targets =
            Enum.flat_map(branches, fn %{nb: nb, rlo: rlo} ->
              if host.has_step_box_moves do
                [{nb, rlo}]
              else
                [{nb, rlo}, {cell_box, rlo}]
              end
            end)

          if Enum.any?(branch_targets, fn {tb, _} -> not box_covered_in_tree?(tb, nxt_tree) end) do
            {:uncovered, u}
          else
            {queue2, seen2, parents2, edges2} =
              Enum.reduce(branch_targets, {rest, seen, parents, edges}, fn {tb, rlo}, acc ->
                v_ids = query_ids(nxt_tree, tb, []) |> Enum.uniq()

                Enum.reduce(v_ids, acc, fn vid, {q_acc, s_acc, p_acc, e_acc} ->
                  v = {nxt_phi, vid}
                  e_acc2 = [{u, v, rlo} | e_acc]

                  if MapSet.member?(s_acc, v) do
                    {q_acc, s_acc, p_acc, e_acc2}
                  else
                    {:queue.in(v, q_acc), MapSet.put(s_acc, v), Map.put(p_acc, v, u), e_acc2}
                  end
                end)
              end)

            bfs_graded_loop(
              host,
              period,
              trees,
              leaves,
              cache,
              queue2,
              seen2,
              parents2,
              edges2
            )
          end
        end
    end
  end

  # Exact integer Bellman-Ford solving `pot[v] >= pot[u] + p - q * rlo` with
  # `pot[u] >= 0`. Returns `{:ok, pot_map}` or `{:bad_cycle, cycle_nodes}`.
  defp bellman_ford_potentials(nodes, edges, p, q) do
    n = length(nodes)
    init_pot = Map.new(nodes, fn u -> {u, 0} end)

    {pot, pred, last_updated} =
      Enum.reduce_while(1..max(n, 1), {init_pot, %{}, nil}, fn _iter, {cur_pot, cur_pred, _} ->
        {pot2, pred2, changed, last_v} =
          Enum.reduce(edges, {cur_pot, cur_pred, false, nil}, fn {u, v, rlo}, {pm, pr, ch, lv} ->
            cand = Map.fetch!(pm, u) + p - q * rlo

            if cand > Map.fetch!(pm, v) do
              {Map.put(pm, v, cand), Map.put(pr, v, u), true, v}
            else
              {pm, pr, ch, lv}
            end
          end)

        if changed do
          {:cont, {pot2, pred2, last_v}}
        else
          {:halt, {pot2, pred2, nil}}
        end
      end)

    if is_nil(last_updated) do
      {:ok, pot}
    else
      # Walk back n steps from last_updated along pred to enter the bad cycle.
      in_cycle =
        Enum.reduce(1..max(n, 1), last_updated, fn _, cur ->
          Map.get(pred, cur, cur)
        end)

      cycle = extract_cycle(in_cycle, pred, [in_cycle], MapSet.new([in_cycle]))
      {:bad_cycle, cycle}
    end
  end

  defp extract_cycle(cur, pred, acc, seen) do
    case Map.get(pred, cur) do
      nil ->
        Enum.reverse(acc)

      nxt ->
        if MapSet.member?(seen, nxt) do
          # Slice from first occurrence of nxt to build the exact simple cycle.
          rev = Enum.reverse(acc)
          idx = Enum.find_index(rev, &(&1 == nxt)) || 0
          Enum.drop(rev, idx)
        else
          extract_cycle(nxt, pred, [nxt | acc], MapSet.put(seen, nxt))
        end
    end
  end

  # Binary search to tighten `cert_rate_num >= p` on the already-verified graph
  # without doing additional KD-tree splits.
  defp tighten_certified_rate(_nodes, [], p, _q, base_pots), do: {p, base_pots}

  defp tighten_certified_rate(nodes, edges, p, q, base_pots) do
    max_rlo = edges |> Enum.map(&elem(&1, 2)) |> Enum.max()
    hi = max(p, q * max_rlo)

    if hi <= p do
      {p, base_pots}
    else
      binary_search_rate(nodes, edges, p, hi, q, p, base_pots, 18)
    end
  end

  defp binary_search_rate(_nodes, _edges, lo, hi, _q, best_p, best_pots, 0) when lo <= hi,
    do: {best_p, best_pots}

  defp binary_search_rate(_nodes, _edges, lo, hi, _q, best_p, best_pots, _steps) when lo >= hi,
    do: {best_p, best_pots}

  defp binary_search_rate(nodes, edges, lo, hi, q, best_p, best_pots, steps) do
    mid = div(lo + hi + 1, 2)

    case bellman_ford_potentials(nodes, edges, mid, q) do
      {:ok, pots} ->
        binary_search_rate(nodes, edges, mid, hi, q, mid, pots, steps - 1)

      {:bad_cycle, _} ->
        binary_search_rate(nodes, edges, lo, mid - 1, q, best_p, best_pots, steps - 1)
    end
  end

  defp check_graded_concrete_cex(_host, _pol, nil, _steps), do: :spurious

  defp check_graded_concrete_cex(host, pol, region, steps) do
    samples = sample_box_points(region, 9)
    sim_steps = min(host.horizon, steps)

    Enum.find_value(samples, :spurious, fn coords ->
      case simulate_graded(host, pol, coords, sim_steps, 0) do
        {:fail_safe, fail_step, fail_coords} ->
          {:real_cex, %{start: coords, fail_step: fail_step, fail_coords: fail_coords}}

        {:fail_rate, tail_rew, tail_n, fail_coords} ->
          {:real_cex,
           %{
             start: coords,
             fail_step: sim_steps,
             fail_coords: fail_coords,
             rate_num: tail_rew,
             rate_den: tail_n
           }}

        {:ok, _, _, _} ->
          nil
      end
    end)
  end

  defp check_cycle_concrete_cex(host, pol, cycle_nodes, leaves_by_phi) do
    period = policy_period(pol)
    sim_steps = min(host.horizon, max(8 * period, 128))

    # First check sample points inside the first cell of the bad cycle at its phase.
    {c_phi, c_lid} = hd(cycle_nodes)
    c_box = Map.fetch!(Map.fetch!(leaves_by_phi, c_phi), c_lid)
    c_samples = sample_box_points(c_box, 5)

    cycle_failed? =
      Enum.any?(c_samples, fn coords ->
        case simulate_graded(host, pol, coords, sim_steps, c_phi) do
          {:fail_safe, _, _} -> true
          {:fail_rate, _, _, _} -> true
          {:ok, _, _, _} -> false
        end
      end)

    # Only report as a real init counterexample if an init_box point at phase 0
    # also fails; otherwise the cycle cell may be an over-approximation outside
    # actual trajectories reachable from init_box.
    if cycle_failed? do
      check_init_confirms_cex(host, pol, sim_steps) || :spurious
    else
      :spurious
    end
  end

  defp check_init_confirms_cex(host, pol, sim_steps) do
    samples = sample_box_points(host.init_box, 9)

    Enum.find_value(samples, fn coords ->
      case simulate_graded(host, pol, coords, sim_steps, 0) do
        {:fail_safe, fail_step, fail_coords} ->
          {:real_cex, %{start: coords, fail_step: fail_step, fail_coords: fail_coords}}

        {:fail_rate, tail_rew, tail_n, fail_coords} ->
          {:real_cex,
           %{
             start: coords,
             fail_step: sim_steps,
             fail_coords: fail_coords,
             rate_num: tail_rew,
             rate_den: tail_n
           }}

        {:ok, _, _, _} ->
          nil
      end
    end)
  end

  defp pick_cycle_refinement(host, pol, cycle_nodes, leaves_by_phi, cache, budget_left) do
    uniq_nodes = Enum.uniq(cycle_nodes)

    if budget_left <= 0 do
      :budget
    else
      # 1. Check synchronized split along any cycle-preserved dimension `d`.
      sync_candidates =
        if length(uniq_nodes) <= budget_left do
          for d <- 0..(host.num_dims - 1),
              res <- [eval_sync_dim_split(host, pol, uniq_nodes, leaves_by_phi, cache, d)],
              res != nil do
            res
          end
        else
          []
        end

      best_sync =
        case sync_candidates do
          [] -> nil
          list -> Enum.max_by(list, fn {gain, _d, _cut} -> gain end)
        end

      case best_sync do
        {gain, dim, cut} when gain > 0 ->
          {:sync_split, uniq_nodes, dim, cut}

        _ ->
          # 2. Fall back to single-cell sensitivity / widest-dim split on the cycle.
          single_candidates =
            for {phi, lid} = node <- uniq_nodes,
                box = Map.fetch!(Map.fetch!(leaves_by_phi, phi), lid),
                {{lo, hi}, d} <- Enum.with_index(box),
                hi > lo do
              cut = div(lo + hi, 2) + 1
              bl = List.replace_at(box, d, {lo, cut - 1})
              br = List.replace_at(box, d, {cut, hi})
              base_bs = Map.fetch!(cache, node)
              base_rlo = base_bs |> Enum.map(& &1.rlo) |> Enum.min(fn -> 0 end)
              l_bs = compute_graded_branches(host, pol, phi, bl)
              r_bs = compute_graded_branches(host, pol, phi, br)
              l_rlo = l_bs |> Enum.map(& &1.rlo) |> Enum.min(fn -> base_rlo end)
              r_rlo = r_bs |> Enum.map(& &1.rlo) |> Enum.min(fn -> base_rlo end)
              rew_gain = min(l_rlo, r_rlo) - base_rlo
              {{rew_gain, hi - lo}, node, d, cut}
            end

          case single_candidates do
            [] ->
              :unsplittable

            list ->
              {_score, node, dim, cut} = Enum.max_by(list, &elem(&1, 0))
              {:single_split, node, dim, cut}
          end
      end
    end
  end

  defp eval_sync_dim_split(host, pol, cycle_nodes, leaves_by_phi, cache, dim) do
    node_boxes =
      Enum.map(cycle_nodes, fn {phi, lid} = node ->
        {node, phi, Map.fetch!(Map.fetch!(leaves_by_phi, phi), lid)}
      end)

    common_lo = node_boxes |> Enum.map(fn {_, _, b} -> elem(Enum.at(b, dim), 0) end) |> Enum.max()
    common_hi = node_boxes |> Enum.map(fn {_, _, b} -> elem(Enum.at(b, dim), 1) end) |> Enum.min()

    if common_lo >= common_hi do
      nil
    else
      cut = div(common_lo + common_hi, 2) + 1

      # Verify dimension `dim` is cycle-preserved across `cut`: every left-half
      # image stays `< cut` and every right-half image stays `>= cut`.
      eval_all =
        Enum.reduce_while(node_boxes, {:ok, 0, 0, 0}, fn {node, phi, box}, {:ok, sb, sl, sr} ->
          {lo, hi} = Enum.at(box, dim)
          bl = List.replace_at(box, dim, {lo, cut - 1})
          br = List.replace_at(box, dim, {cut, hi})
          l_bs = compute_graded_branches(host, pol, phi, bl)
          r_bs = compute_graded_branches(host, pol, phi, br)

          preserved? =
            Enum.all?(l_bs, fn %{nb: nb} -> elem(Enum.at(nb, dim), 1) < cut end) and
              Enum.all?(r_bs, fn %{nb: nb} -> elem(Enum.at(nb, dim), 0) >= cut end)

          if not preserved? do
            {:halt, :not_preserved}
          else
            base_rlo = Map.fetch!(cache, node) |> Enum.map(& &1.rlo) |> Enum.min(fn -> 0 end)
            l_rlo = l_bs |> Enum.map(& &1.rlo) |> Enum.min(fn -> base_rlo end)
            r_rlo = r_bs |> Enum.map(& &1.rlo) |> Enum.min(fn -> base_rlo end)
            {:cont, {:ok, sb + base_rlo, sl + l_rlo, sr + r_rlo}}
          end
        end)

      case eval_all do
        :not_preserved -> nil
        {:ok, sum_base, sum_l, sum_r} -> {min(sum_l, sum_r) - sum_base, dim, cut}
      end
    end
  end

  defp pick_graded_path_split(path, leaves_by_phi) do
    candidates =
      path
      |> Enum.reverse()
      |> Enum.with_index()
      |> Enum.map(fn {{phi, lid} = node, pos} ->
        b = Map.fetch!(Map.fetch!(leaves_by_phi, phi), lid)

        {{lo, hi}, dim} =
          b
          |> Enum.with_index()
          |> Enum.max_by(fn {{l, h}, _d} -> h - l end)

        {node, dim, lo, hi, hi - lo, pos}
      end)

    {node, dim, lo, hi, width, _pos} =
      Enum.max_by(candidates, fn {_node, _dim, _lo, _hi, w, pos} -> {w, -pos} end)

    if width == 0, do: :unsplittable, else: {node, dim, div(lo + hi, 2) + 1}
  end

  defp apply_graded_split(host, pol, trees, leaves_by_phi, cache, next_id, {phi, tid}, dim, cut) do
    b = Map.fetch!(Map.fetch!(leaves_by_phi, phi), tid)
    {lo, hi} = Enum.at(b, dim)
    bl = List.replace_at(b, dim, {lo, cut - 1})
    br = List.replace_at(b, dim, {cut, hi})
    id_l = next_id
    id_r = next_id + 1
    tree_phi = Map.fetch!(trees, phi)
    tree_phi2 = replace_leaf(tree_phi, tid, dim, cut, id_l, id_r, bl, br)
    trees2 = Map.put(trees, phi, tree_phi2)

    cache2 =
      cache
      |> Map.delete({phi, tid})
      |> Map.put({phi, id_l}, compute_graded_branches(host, pol, phi, bl))
      |> Map.put({phi, id_r}, compute_graded_branches(host, pol, phi, br))

    {trees2, next_id + 2, cache2}
  end

  defp prune_pot_tree({:leaf, id, box}, phi, seen, pots) do
    if MapSet.member?(seen, {phi, id}) do
      {:leaf, box, Map.fetch!(pots, {phi, id})}
    else
      :fail
    end
  end

  defp prune_pot_tree({:split, d, c, l, r}, phi, seen, pots) do
    nl = prune_pot_tree(l, phi, seen, pots)
    nr = prune_pot_tree(r, phi, seen, pots)
    if nl == :fail and nr == :fail, do: :fail, else: {:split, d, c, nl, nr}
  end

  defp prune_pot_tree(:fail, _phi, _seen, _pots), do: :fail

  defp box_covered_in_tree?(_b, :fail), do: false
  defp box_covered_in_tree?(b, {:leaf, _id, c}) when is_list(c), do: box_sub?(b, c)
  defp box_covered_in_tree?(b, {:leaf, c}) when is_list(c), do: box_sub?(b, c)
  defp box_covered_in_tree?(b, {:leaf, c, _pot}) when is_list(c), do: box_sub?(b, c)

  defp box_covered_in_tree?(b, {:split, dim, cut, l, r}) do
    {lo, hi} = Enum.at(b, dim)

    cond do
      hi < cut ->
        box_covered_in_tree?(b, l)

      lo >= cut ->
        box_covered_in_tree?(b, r)

      true ->
        box_covered_in_tree?(List.replace_at(b, dim, {lo, cut - 1}), l) and
          box_covered_in_tree?(List.replace_at(b, dim, {cut, hi}), r)
    end
  end

  defp collect_graded_witnesses(host, pol, period, pruned_trees) do
    witnesses =
      Enum.reduce(0..(period - 1), %{}, fn phi, acc ->
        tree = Map.fetch!(pruned_trees, phi)
        boxes = collect_pruned_boxes(tree, [])

        branch_boxes_by_action =
          Enum.reduce(boxes, %{}, fn box, b_acc ->
            Enum.reduce(policy_branches_at(pol, phi, [box]), b_acc, fn {tb, act}, m ->
              Map.update(m, act, [tb], &[tb | &1])
            end)
          end)

        # Pass 1: fast sampling inside each tightened branch box.
        acc1 =
          Enum.reduce(boxes, acc, fn box, m ->
            Enum.reduce(policy_branches_at(pol, phi, [box]), m, fn {tb, act}, m2 ->
              if Map.has_key?(m2, {phi, act}) do
                m2
              else
                pts = branch_sample_points(tb, host.bias)

                found =
                  Enum.find(pts, fn coords ->
                    valid_in_tree_point?(host, tree, coords) and
                      eval_policy_at(pol, phi, coords) == act
                  end)

                if found, do: Map.put(m2, {phi, act}, found), else: m2
              end
            end)
          end)

        # Pass 2: sound branch-and-bound bisection fallback for any (phi, act)
        # with non-empty tightened branch boxes missed by fast sampling.
        target_actions =
          host.actions
          |> Enum.filter(&Map.has_key?(branch_boxes_by_action, &1))

        Enum.reduce(target_actions, acc1, fn act, m ->
          if Map.has_key?(m, {phi, act}) do
            m
          else
            tbs = Map.fetch!(branch_boxes_by_action, act) |> Enum.reverse()

            case search_branch_witness_at(host, pol, phi, tree, tbs, act) do
              {:ok, coords} -> Map.put(m, {phi, act}, coords)
              nil -> m
            end
          end
        end)
      end)

    out_witness = find_out_witness_all(host, period, pruned_trees)
    {witnesses, out_witness}
  end

  defp find_point_for_action_at(host, pol, phi, tree, box, target_act) do
    pts = branch_sample_points(box, host.bias)

    Enum.find_value(pts, :none, fn coords ->
      if valid_in_tree_point?(host, tree, coords) and
           eval_policy_at(pol, phi, coords) == target_act do
        {:ok, coords}
      else
        nil
      end
    end)
  end

  defp search_branch_witness_at(host, pol, phi, tree, init_boxes, target_act, budget \\ 2048) do
    queue = :queue.from_list(init_boxes)
    bfs_branch_witness_at(host, pol, phi, tree, target_act, queue, budget)
  end

  defp bfs_branch_witness_at(_host, _pol, _phi, _tree, _target_act, _queue, 0), do: nil

  defp bfs_branch_witness_at(host, pol, phi, tree, target_act, queue, budget) do
    case :queue.out(queue) do
      {:empty, _} ->
        nil

      {{:value, sub}, rest} ->
        case find_point_for_action_at(host, pol, phi, tree, sub, target_act) do
          {:ok, coords} ->
            {:ok, coords}

          :none ->
            case widest_splittable_dim(sub) do
              :singleton ->
                bfs_branch_witness_at(host, pol, phi, tree, target_act, rest, budget - 1)

              {dim, lo, hi} ->
                mid = div(lo + hi, 2)
                left = List.replace_at(sub, dim, {lo, mid})
                right = List.replace_at(sub, dim, {mid + 1, hi})

                children =
                  for ch <- [left, right],
                      {tb, a} <- policy_branches_at(pol, phi, [ch]),
                      a == target_act do
                    tb
                  end

                queue2 = Enum.reduce(children, rest, &:queue.in/2)
                bfs_branch_witness_at(host, pol, phi, tree, target_act, queue2, budget - 1)
            end
        end
    end
  end

  defp find_out_witness_all(host, period, pruned_trees) do
    center = Enum.map(host.safe_box, fn {lo, hi} -> div(lo + hi, 2) end)

    per_dim_hi =
      host.safe_box
      |> Enum.with_index()
      |> Enum.map(fn {{_lo, hi}, d} -> List.replace_at(center, d, hi + 1) end)

    per_dim_lo =
      host.safe_box
      |> Enum.with_index()
      |> Enum.flat_map(fn {{lo, _hi}, d} ->
        if lo > 0, do: [List.replace_at(center, d, lo - 1)], else: []
      end)

    candidates =
      ([
         Enum.map(host.safe_box, fn {_lo, hi} -> hi + 1 end),
         Enum.map(host.safe_box, fn {lo, _hi} -> max(lo - 1, 0) end),
         List.duplicate(0, host.num_dims),
         Enum.map(host.safe_box, fn {_lo, hi} -> hi + 10 end)
       ] ++ per_dim_hi ++ per_dim_lo)
      |> Enum.uniq()

    outside_all? = fn coords ->
      Enum.all?(0..(period - 1), fn phi ->
        not in_tree?(Map.fetch!(pruned_trees, phi), coords)
      end)
    end

    Enum.find(candidates, fn coords ->
      coords_back = host.get_coords.(host.mk_state.(coords))
      outside_all?.(coords_back) and coords_back == coords
    end) ||
      Enum.find(candidates, fn coords ->
        coords_back = host.get_coords.(host.mk_state.(coords))
        outside_all?.(coords_back)
      end)
  end

  defp count_all_leaves(leaves_by_phi) do
    leaves_by_phi |> Map.values() |> Enum.map(&map_size/1) |> Enum.sum()
  end

  defp box_hull(a, b) do
    Enum.zip(a, b)
    |> Enum.map(fn {{l1, h1}, {l2, h2}} -> {min(l1, l2), max(h1, h2)} end)
  end

  defp box_hull_many([first | rest]) do
    Enum.reduce(rest, first, &box_hull/2)
  end

  @doc false
  def box_sub?(a, b) do
    Enum.zip(a, b)
    |> Enum.all?(fn {{lo1, hi1}, {lo2, hi2}} -> lo2 <= lo1 and hi1 <= hi2 end)
  end

  @doc false
  def point_in_box?(coords, box) do
    Enum.zip(coords, box)
    |> Enum.all?(fn {u, {lo, hi}} -> lo <= u and u <= hi end)
  end

  defp intersect_boxes(a, b) do
    inter =
      Enum.zip(a, b)
      |> Enum.map(fn {{l1, h1}, {l2, h2}} -> {max(l1, l2), min(h1, h2)} end)

    if Enum.any?(inter, fn {l, h} -> l > h end), do: nil, else: inter
  end
end
