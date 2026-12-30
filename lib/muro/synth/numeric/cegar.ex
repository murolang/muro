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
  @type tree ::
          :fail
          | {:leaf, box()}
          | {:split, non_neg_integer(), non_neg_integer(), tree(), tree()}

  @doc false
  def default_max_splits, do: @default_max_splits

  @doc """
  Evaluate a numeric `PredProg` on biased coordinates.
  """
  @spec eval_pred(pred(), [non_neg_integer()]) :: boolean()
  def eval_pred(true, _coords), do: true
  def eval_pred(false, _coords), do: false
  def eval_pred({:feat, f}, coords), do: Features.eval(f, coords)
  def eval_pred({:not, q}, coords), do: not eval_pred(q, coords)
  def eval_pred({:and, q, r}, coords), do: eval_pred(q, coords) and eval_pred(r, coords)
  def eval_pred({:or, q, r}, coords), do: eval_pred(q, coords) or eval_pred(r, coords)

  @doc """
  Evaluate a `PolicyProg` on biased coordinates, returning the chosen action name.
  """
  @spec eval_policy(policy_prog(), [non_neg_integer()]) :: String.t()
  def eval_policy({:action, a}, _coords), do: a

  def eval_policy({:branch, pred, tb, fb}, coords) do
    if eval_pred(pred, coords), do: eval_policy(tb, coords), else: eval_policy(fb, coords)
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
  def tighten_pred({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, true, box) do
    tighten_le(ps, cl + 1, ns, cr, box)
  end

  def tighten_pred({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, false, box) do
    tighten_le(ns, cr, ps, cl, box)
  end

  def tighten_pred(true, true, box), do: [box]
  def tighten_pred(true, false, _box), do: []
  def tighten_pred(false, true, _box), do: []
  def tighten_pred(false, false, box), do: [box]
  def tighten_pred({:not, q}, bit, box), do: tighten_pred(q, not bit, box)

  def tighten_pred({:and, q, r}, true, box) do
    Enum.flat_map(tighten_pred(q, true, box), &tighten_pred(r, true, &1))
  end

  def tighten_pred({:and, q, r}, false, box) do
    tighten_pred(q, false, box) ++ tighten_pred(r, false, box)
  end

  def tighten_pred({:or, q, r}, true, box) do
    tighten_pred(q, true, box) ++ tighten_pred(r, true, box)
  end

  def tighten_pred({:or, q, r}, false, box) do
    Enum.flat_map(tighten_pred(q, false, box), &tighten_pred(r, false, &1))
  end

  @doc """
  Collect all `{tightened_box, action}` pairs reachable from `box` under `policy_prog`.
  Matches Muro's `policy-bl-valid-bool` order.
  """
  @spec policy_branches(policy_prog(), [box()]) :: [{box(), String.t()}]
  def policy_branches({:action, act}, boxes) do
    Enum.map(boxes, fn b -> {b, act} end)
  end

  def policy_branches({:branch, pred, tb, fb}, boxes) do
    t_boxes = Enum.flat_map(boxes, &tighten_pred(pred, true, &1))
    f_boxes = Enum.flat_map(boxes, &tighten_pred(pred, false, &1))
    policy_branches(tb, t_boxes) ++ policy_branches(fb, f_boxes)
  end

  @doc """
  Distinct action names occurring in reachable syntactic branches of `policy_prog`.
  """
  @spec policy_actions(policy_prog()) :: [String.t()]
  def policy_actions(pol) do
    collect_policy_actions(pol, []) |> Enum.reverse() |> Enum.uniq()
  end

  defp collect_policy_actions({:action, a}, acc), do: [a | acc]
  defp collect_policy_actions({:branch, true, tb, _fb}, acc), do: collect_policy_actions(tb, acc)
  defp collect_policy_actions({:branch, false, _tb, fb}, acc), do: collect_policy_actions(fb, acc)

  defp collect_policy_actions({:branch, _pred, tb, fb}, acc) do
    collect_policy_actions(fb, collect_policy_actions(tb, acc))
  end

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

  defp collect_id_leaves({:leaf, id, box}, acc), do: Map.put(acc, id, box)

  defp collect_id_leaves({:split, _d, _c, l, r}, acc) do
    collect_id_leaves(r, collect_id_leaves(l, acc))
  end

  defp query_ids({:leaf, id, _box}, _qbox, acc), do: [id | acc]

  defp query_ids({:split, dim, cut, l, r}, qbox, acc) do
    {lo, hi} = Enum.at(qbox, dim)
    acc = if lo < cut, do: query_ids(l, qbox, acc), else: acc
    if hi >= cut, do: query_ids(r, qbox, acc), else: acc
  end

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

  @doc """
  Check whether concrete coordinates `coords` belong to a pruned KD-tree.
  Matches Muro's `in-tree-bool`.
  """
  @spec in_tree?(tree(), [non_neg_integer()]) :: boolean()
  def in_tree?(:fail, _coords), do: false
  def in_tree?({:leaf, box}, coords), do: point_in_box?(coords, box)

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

  def collect_pruned_boxes({:split, _d, _c, l, r}, acc) do
    collect_pruned_boxes(r, collect_pruned_boxes(l, acc))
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
