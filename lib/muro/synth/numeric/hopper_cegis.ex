defmodule Muro.Synth.Numeric.HopperCegis do
  @moduledoc false

  # Pure Muro-only two-phase CEGIS synthesizer for Q40 numeric environment books
  # (`mix muro.synth --on numeric`).
  #
  # Reads all dimensions, horizon, initial state, reset radius, action axes,
  # observation function (`obsAt`), policy evaluator (`evalPolicy`), and step
  # dynamics (`step`) directly from the opened `:q40` `Host` of the passed Muro
  # book. Searches factored decision-tree policies (`PolicyProg` over generic
  # CSH-RL Feature Template Language linear half-space features `LinFeat`,
  # https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) using ONLY
  # Muro's own emitted Rust binary (`Muro.Synth.Numeric.HopperRunner`, verified
  # 0-ULP bit-exact against Muro-emitted Elixir). Zero external simulators, zero
  # Python/NumPy/RL libraries, and zero hand-seeded control rules.

  alias Muro.Synth.Numeric.{HopperRunner, Host}

  @max_terms_per_feat 6
  @default_max_tree_depth 2
  @default_beam_size 8
  @default_max_ms 330_000
  @default_phase1_ms 85_000
  @default_max_rounds 100
  @default_threads 2
  @default_scale 1_099_511_627_776

  @doc """
  Run pure Muro-only CEGIS policy synthesis on a Q40 numeric book path.
  """
  def run(path, opts \\ []) when is_binary(path) and is_list(opts) do
    host_opts = Keyword.take(opts, [:fuel, :book])

    case Host.open(path, host_opts) do
      {:error, _kind, _msg} = err ->
        err

      {:ok, %{mode: :q40} = host} ->
        run_host(host, opts)

      {:ok, _other} ->
        {:error, :usage, "book #{path} does not implement the Q40 numeric synthesis interface"}
    end
  end

  @doc """
  Run pure Muro-only CEGIS policy synthesis on an already-opened `:q40` `Host`.
  """
  def run_host(%{mode: :q40} = host, opts \\ []) when is_list(opts) do
    t0 = System.monotonic_time(:millisecond)
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    anchor = Keyword.get(opts, :anchor, Path.dirname(host.path))
    regen_cmd = Keyword.get(opts, :regen_cmd)
    checker = Keyword.get(opts, :checker, fn file, f -> Muro.check_file(file, fuel: f) end)
    target_horizon = Keyword.get(opts, :horizon, host.horizon)
    depth = Keyword.get(opts, :depth, 0)
    max_tree_depth = Keyword.get(opts, :max_depth, max(depth, @default_max_tree_depth))
    max_rounds = Keyword.get(opts, :max_rounds, @default_max_rounds)
    max_ms = Keyword.get(opts, :max_ms, @default_max_ms)
    phase1_ms = Keyword.get(opts, :phase1_ms, min(@default_phase1_ms, div(max_ms, 3)))
    beam_size = Keyword.get(opts, :beam_size, @default_beam_size)
    threads = Keyword.get(opts, :threads, @default_threads)
    verify_count = Keyword.get(opts, :verify_starts, 32)

    case HopperRunner.start(host, threads: threads, verify_elixir: true) do
      {:error, msg} ->
        {:error, :storage, msg}

      {:ok, runner} ->
        try do
          do_cegis(
            host,
            runner,
            anchor,
            regen_cmd,
            checker,
            fuel,
            target_horizon,
            depth,
            max_tree_depth,
            max_rounds,
            max_ms,
            phase1_ms,
            beam_size,
            verify_count,
            t0
          )
        after
          HopperRunner.stop(runner)
        end
    end
  end

  defp do_cegis(
         host,
         runner,
         anchor,
         regen_cmd,
         checker,
         fuel,
         target_horizon,
         depth,
         max_tree_depth,
         max_rounds,
         max_ms,
         phase1_ms,
         beam_size,
         verify_count,
         t0
       ) do
    all_verify = build_init_box_starts(host, verify_count)
    initial_cex = Enum.take(all_verify, min(4, length(all_verify)))
    phase1_h = min(250, target_horizon)
    scale = host.scale
    q_weight_unit = max(div(scale, 16), 1)
    q_thr_unit = max(div(scale, 64), 1)

    state0 = %{
      host: host,
      runner: runner,
      num_dims: host.num_dims,
      num_axes: host.policy_schema.num_axes,
      axis_counts: Enum.map(host.policy_schema.axes, &length(&1.ctors)),
      scale: scale,
      q_weight_unit: q_weight_unit,
      q_thr_unit: q_thr_unit,
      depth: depth,
      max_tree_depth: max_tree_depth,
      cex_starts: initial_cex,
      verify_starts: all_verify,
      cex_log: [],
      horizon: phase1_h,
      target_horizon: target_horizon,
      phase: 1,
      beam_size: beam_size,
      max_rounds: max_rounds,
      max_ms: max_ms,
      phase1_ms: phase1_ms,
      t0: t0,
      total_steps: 0,
      total_eval_ms: 0,
      considered: 0,
      rounds_run: 0,
      best_verified_surv: 0,
      best_verified_ret: -1_000_000 * scale,
      screen_h_hint: min(160, phase1_h),
      last_verify_min_steps: 0
    }

    # Stage 1: Evaluate constant policies (depth 0, zero domain knowledge).
    const_pols = build_constant_policies(state0.axis_counts, 64)
    {scored_consts, st1} = evaluate_candidates(state0, const_pols)
    top_consts = scored_consts |> select_diverse_beam(3, phase1_h)

    # Stage 2: Exhaustive generic 1-feature single-axis sweep from top constant seeds
    # plus deterministic generic multi-axis FTL seeds (skipped when max_tree_depth == 0).
    {scored_seeds, st2} =
      if max_tree_depth >= 1 do
        axis_sweeps =
          top_consts
          |> Enum.flat_map(fn {pol, _res} -> single_feature_sweep(pol, st1) end)
          |> Enum.uniq()
          |> Enum.take(180)

        multi_seeds = generic_multi_axis_seeds(120, 202_601, st1)
        evaluate_candidates(st1, Enum.uniq(axis_sweeps ++ multi_seeds))
      else
        {[], st1}
      end

    beam0 = (scored_consts ++ scored_seeds) |> select_diverse_beam(beam_size, phase1_h)

    # Stage 3A (Phase 1): Forward-progress & survival discovery at H = min(250, target).
    {beam_p1, st_p1} = cegis_loop(beam0, st2, 1, [])

    # Stage 3B (Phase 2): Escalate diverse beam to full target_horizon with CEGIS feedback.
    st_p2_init = %{st_p1 | phase: 2, horizon: target_horizon}
    beam_p1_pols = Enum.map(beam_p1, &elem(&1, 0))
    {re_scored, st_p2_re} = evaluate_candidates(st_p2_init, beam_p1_pols)
    beam_p2_start = select_diverse_beam(re_scored, beam_size, target_horizon)
    {beam_p2_v, st_p2_v} = maybe_verify_cex(beam_p2_start, st_p2_re)

    {final_beam, st4} = cegis_loop(beam_p2_v, st_p2_v, st_p1.rounds_run + 1, [])

    # Pick the best policy at full target_horizon across the final beam + verified check.
    top_final_pols = final_beam |> Enum.take(4) |> Enum.map(&elem(&1, 0)) |> Enum.uniq()

    {:ok, final_eval} =
      HopperRunner.eval_batch(runner, top_final_pols, all_verify, target_horizon)

    {best_pol_raw, best_vres_raw} =
      Enum.zip(top_final_pols, final_eval.results)
      |> Enum.min_by(fn {p, r} -> rank_key(p, r, target_horizon) end)

    st4b = %{
      st4
      | total_steps: st4.total_steps + final_eval.steps_executed,
        total_eval_ms: st4.total_eval_ms + final_eval.elapsed_ms
    }

    # Stage 4: Compact simplification / pruning pass on `verify_starts`,
    # preserving survival (min/mean steps) and >= 99% of returns (min/mean).
    {best_pol, verify_res, st5} = prune_policy(best_pol_raw, best_vres_raw, st4b)

    total_steps = st5.total_steps
    total_eval_ms = st5.total_eval_ms
    total_wall_ms = max(System.monotonic_time(:millisecond) - t0, 1)
    sps = round(total_steps * 1000 / max(total_eval_ms, 1))

    # Cross-check winning policy on Muro-emitted Elixir for 0-ULP confirmation
    # and extract branch-covering concrete witness states.
    elixir_check = verify_winner_on_elixir(host, best_pol, min(5, target_horizon))

    stats = %{
      total_steps: total_steps,
      eval_ms: total_eval_ms,
      wall_ms: total_wall_ms,
      steps_per_sec: sps,
      considered: st5.considered,
      rounds: st5.rounds_run,
      cex_count: length(st5.cex_starts),
      verify_count: length(all_verify),
      target_horizon: target_horizon,
      min_steps: verify_res.min_steps,
      mean_steps: verify_res.mean_steps,
      min_return: verify_res.min_return_q40 / scale,
      mean_return: verify_res.mean_return_q40 / scale,
      min_dx: verify_res.min_dx_q40 / scale,
      mean_dx: verify_res.mean_dx_q40 / scale,
      all_survived: verify_res.all_survived,
      origin_act0: elixir_check.origin_act0,
      origin_steps: elixir_check.origin_steps,
      origin_ret: elixir_check.origin_ret / scale,
      witness_coords: elixir_check.witness_coords,
      witness_healthy: elixir_check.witness_healthy,
      witness_ret_q40: elixir_check.witness_ret_q40,
      branch_witnesses: elixir_check.branch_witnesses,
      threads: runner.threads
    }

    book_text = render_policy_book(host, anchor, best_pol, stats, regen_cmd)
    program_text = render_policy_comment(best_pol, host)

    case check_rendered_book(book_text, anchor, checker, fuel) do
      :ok ->
        lines = format_report_lines(host, best_pol, stats, st5.cex_log)

        {:ok,
         %{
           status: :policy,
           program: best_pol,
           program_text: program_text,
           book: book_text,
           versions: [st5.considered, 1],
           cex: Enum.reverse(st5.cex_log),
           certificate: nil,
           considered: st5.considered,
           enum_ms: total_wall_ms,
           lines: lines
         }}

      {:error, :storage, msg} ->
        {:error, :storage, msg}

      {:error, :book, check_err} ->
        {:error, :book, "synthesized Q40 policy book failed Muro check:\n#{check_err}"}
    end
  end

  # --- Main CEGIS refinement loop ---------------------------------------------

  defp cegis_loop(beam, state, round, _prev_gains)
       when round > state.max_rounds do
    {beam, %{state | rounds_run: round - 1}}
  end

  defp cegis_loop(beam, state, round, prev_gains) do
    elapsed = System.monotonic_time(:millisecond) - state.t0
    phase_limit = if state.phase == 1, do: state.phase1_ms, else: state.max_ms

    if elapsed >= phase_limit or state.max_tree_depth == 0 do
      {beam, %{state | rounds_run: round - 1}}
    else
      delta_w = Enum.at([16, 8, 4, 2, 1, 8, 4, 2, 1], rem(round - 1, 9)) * state.q_weight_unit
      delta_t = Enum.at([32, 16, 8, 4, 2, 1, 8, 4, 2], rem(round - 1, 9)) * state.q_thr_unit
      axis_focus = rem(round - 1, state.num_axes)

      # Adaptive screening horizon: look at least 150 steps past the current
      # champion's failure point so CEGIS sees survival improvements.
      {_champ_now, champ_now_res} = hd(beam)
      dyn_screen_h = min(state.horizon, max(160, champ_now_res.min_steps + 150))
      state = %{state | screen_h_hint: dyn_screen_h}

      cands =
        build_round_candidates(beam, state, round, axis_focus, delta_w, delta_t, prev_gains)
        |> Enum.uniq()
        |> Enum.reject(fn p -> Enum.any?(beam, fn {bp, _} -> bp == p end) end)

      if cands == [] do
        cegis_loop(beam, %{state | rounds_run: round}, round + 1, [])
      else
        {scored, st2} = evaluate_candidates(state, cands)
        {old_best_pol, old_best_res} = hd(beam)

        new_gains =
          scored
          |> Enum.filter(fn {_p, r} -> better_score?(r, old_best_res, st2.horizon) end)
          |> Enum.sort_by(fn {p, r} -> rank_key(p, r, st2.horizon) end)
          |> Enum.take(6)
          |> Enum.map(&elem(&1, 0))

        merged = (beam ++ scored) |> select_diverse_beam(st2.beam_size, st2.horizon)
        {new_best_pol, new_best_res} = hd(merged)

        # Trigger CEGIS counterexample feedback in Phase 2 whenever the champion
        # reaches full horizon OR advances its worst-case survival by >= 40 steps.
        should_verify? =
          st2.phase == 2 and
            new_best_pol != old_best_pol and
            (new_best_res.min_steps >= st2.horizon or
               new_best_res.min_steps >= st2.last_verify_min_steps + 40)

        {merged2, st3} =
          if should_verify? do
            maybe_verify_cex(merged, %{st2 | last_verify_min_steps: new_best_res.min_steps})
          else
            {merged, st2}
          end

        cegis_loop(merged2, %{st3 | rounds_run: round}, round + 1, new_gains)
      end
    end
  end

  defp maybe_verify_cex(beam, state) do
    {best_pol, best_res} = hd(beam)

    if best_res.min_steps < min(150, state.horizon) do
      {beam, state}
    else
      {:ok, ver} =
        HopperRunner.eval_batch(state.runner, [best_pol], state.verify_starts, state.horizon)

      [vres] = ver.results

      st1 = %{
        state
        | total_steps: state.total_steps + ver.steps_executed,
          total_eval_ms: state.total_eval_ms + ver.elapsed_ms
      }

      if vres.all_survived do
        st2 = %{
          st1
          | best_verified_surv: max(st1.best_verified_surv, state.horizon),
            best_verified_ret: max(st1.best_verified_ret, vres.min_return_q40)
        }

        {beam, st2}
      else
        cex_start = Enum.at(st1.verify_starts, vres.worst_start_idx)

        if cex_start in st1.cex_starts or length(st1.cex_starts) >= 12 do
          {beam, st1}
        else
          cex_entry = %{
            carrier: cex_start,
            predicted: vres.min_steps,
            oracle: st1.horizon,
            fed: true,
            pair: nil,
            agrees: false,
            reason: "unhealthy at step #{vres.fail_step} (target #{st1.horizon})"
          }

          st2 = %{
            st1
            | cex_starts: st1.cex_starts ++ [cex_start],
              cex_log: [cex_entry | st1.cex_log]
          }

          beam_pols = Enum.map(beam, &elem(&1, 0))
          {re_scored, st3} = evaluate_candidates(st2, beam_pols)
          {select_diverse_beam(re_scored, st3.beam_size, st3.horizon), st3}
        end
      end
    end
  end

  # --- Generic FTL candidate generation ---------------------------------------

  defp build_constant_policies(axis_counts, limit) do
    per_axis = Enum.map(axis_counts, fn k -> Enum.map(0..(k - 1), &{:leaf, &1}) end)

    bounded_cartesian(per_axis, limit)
    |> Enum.map(fn tuple -> {:q40_policy, tuple} end)
  end

  defp ctor_pairs(k) when k == 2, do: [{0, 1}, {1, 0}]
  defp ctor_pairs(k) when k == 3, do: [{0, 2}, {2, 0}, {0, 1}, {1, 2}]

  defp ctor_pairs(k) when k >= 4 do
    [{0, k - 1}, {k - 1, 0}, {0, 1}, {k - 2, k - 1}]
  end

  defp single_feature_sweep(pol, state) do
    for axis_idx <- 0..(state.num_axes - 1),
        k = Enum.at(state.axis_counts, axis_idx),
        dim <- 0..(state.num_dims - 1),
        sign <- [1, -1],
        {c1, c2} <- ctor_pairs(k) do
      feat = {[{dim, sign * state.scale}], 0}
      put_axis(pol, axis_idx, {:branch, feat, {:leaf, c1}, {:leaf, c2}})
    end
  end

  # Deterministic, domain-agnostic multi-axis linear FTL policies over the book's
  # `num_dims` centered observations and `num_axes` action axes.
  defp generic_multi_axis_seeds(count, seed0, state) do
    init_depth = min(max(state.depth, 1), state.max_tree_depth)

    {pols, _} =
      Enum.map_reduce(1..count, seed0, fn _, rng ->
        {axes_rev, rng_after} =
          Enum.reduce(0..(state.num_axes - 1), {[], rng}, fn ax_idx, {acc, r} ->
            k = Enum.at(state.axis_counts, ax_idx)
            {prog, r2} = rand_axis_prog(r, k, init_depth, state)
            {[prog | acc], r2}
          end)

        {{:q40_policy, Enum.reverse(axes_rev)}, rng_after}
      end)

    Enum.uniq(pols)
  end

  defp rand_axis_prog(rng, k, max_d, _state) when max_d <= 0 do
    {ci, r1} = lcg_range(rng, k)
    {{:leaf, ci}, r1}
  end

  defp rand_axis_prog(rng, k, max_d, state) do
    {choice, r1} = lcg_range(rng, 4)

    if choice == 0 do
      {ci, r2} = lcg_range(r1, k)
      {{:leaf, ci}, r2}
    else
      {n_terms, r2} = lcg_range(r1, min(2, state.num_dims))
      {terms, r3} = rand_terms(n_terms + 1, r2, %{}, state)
      {thr_k, r4} = lcg_range(r3, 9)
      thr = (thr_k - 4) * 4 * state.q_thr_unit

      if max_d >= 2 do
        {side, r5} = lcg_range(r4, 2)
        pairs = ctor_pairs(k)
        {pair_i, r6} = lcg_range(r5, length(pairs))
        {c1, c2} = Enum.at(pairs, pair_i)

        if side == 0 do
          {sub, r7} = rand_axis_prog(r6, k, max_d - 1, state)
          {{:branch, {normalize_terms(terms), thr}, sub, {:leaf, c2}}, r7}
        else
          {sub, r7} = rand_axis_prog(r6, k, max_d - 1, state)
          {{:branch, {normalize_terms(terms), thr}, {:leaf, c1}, sub}, r7}
        end
      else
        pairs = ctor_pairs(k)
        {pair_i, r5} = lcg_range(r4, length(pairs))
        {c1, c2} = Enum.at(pairs, pair_i)
        {{:branch, {normalize_terms(terms), thr}, {:leaf, c1}, {:leaf, c2}}, r5}
      end
    end
  end

  defp rand_terms(0, rng, acc, _state), do: {acc, rng}

  defp rand_terms(n, rng, acc, state) do
    {d, r1} = lcg_range(rng, state.num_dims)
    {wi, r2} = lcg_range(r1, 6)
    w = Enum.at([-2, -1, -1, 1, 1, 2], wi) * state.scale
    rand_terms(n - 1, r2, Map.put(acc, d, w), state)
  end

  defp lcg_next(s), do: rem(s * 1_103_515_245 + 12_345, 2_147_483_648)

  defp lcg_range(s, n) do
    s2 = lcg_next(s)
    {rem(div(s2, 65_536), n), s2}
  end

  defp build_round_candidates(beam, state, round, axis_focus, delta_w, delta_t, prev_gains) do
    {champ_pol, champ_res} = hd(beam)

    # 1. Single-axis mutations on the champion across all axes.
    champ_muts =
      for ax <- 0..(state.num_axes - 1),
          k = Enum.at(state.axis_counts, ax),
          mut <-
            mutate_axis(
              get_axis(champ_pol, ax),
              k,
              champ_res.fail_obs_q40,
              delta_w,
              delta_t,
              true,
              0,
              state
            )
            |> Enum.take(18) do
        put_axis(champ_pol, ax, mut)
      end

    # 2. Focused single-axis mutations on diverse beam members.
    k_focus = Enum.at(state.axis_counts, axis_focus)

    other_muts =
      beam
      |> Enum.slice(1, 5)
      |> Enum.flat_map(fn {pol, res} ->
        for mut <-
              mutate_axis(
                get_axis(pol, axis_focus),
                k_focus,
                res.fail_obs_q40,
                delta_w,
                delta_t,
                false,
                0,
                state
              )
              |> Enum.take(10) do
          put_axis(pol, axis_focus, mut)
        end
      end)

    # 3. Simultaneous multi-axis generic FTL perturbations.
    {joint_muts, _} =
      Enum.map_reduce(1..24, 10_007 * round + 37, fn idx, rng ->
        {base_pol, _} = Enum.at(beam, rem(idx - 1, length(beam)))
        perturb_multi_axis(base_pol, delta_w, delta_t, rng, state)
      end)

    # 4. Cross-axis recombination across beam + previous-round improving policies.
    pool = (Enum.map(beam, &elem(&1, 0)) ++ prev_gains) |> Enum.uniq()

    recomb =
      if state.num_axes >= 2 do
        per_axis_pools =
          Enum.map(0..(state.num_axes - 1), fn ax ->
            pool |> Enum.map(&get_axis(&1, ax)) |> Enum.uniq() |> Enum.take(4)
          end)

        bounded_cartesian(per_axis_pools, 24)
        |> Enum.map(fn tuple -> {:q40_policy, tuple} end)
      else
        []
      end

    # 5. Periodic tree growth up to `state.max_tree_depth`.
    deep_muts =
      if rem(round, 3) == 0 and state.max_tree_depth >= 2 do
        for ax <- 0..(state.num_axes - 1),
            k = Enum.at(state.axis_counts, ax),
            mut <-
              tree_growth_mutations(
                get_axis(champ_pol, ax),
                k,
                champ_res.fail_obs_q40,
                0,
                state
              )
              |> Enum.take(8) do
          put_axis(champ_pol, ax, mut)
        end
      else
        []
      end

    (champ_muts ++ other_muts ++ joint_muts ++ recomb ++ deep_muts)
    |> Enum.uniq()
    |> Enum.take(96)
  end

  defp perturb_multi_axis(pol, delta_w, delta_t, rng, state) do
    all_axes = Enum.to_list(0..(state.num_axes - 1))

    {axes_to_hit, r1} =
      if state.num_axes <= 2 do
        {all_axes, rng}
      else
        {n_choice, r_next} = lcg_range(rng, 2)
        {if(n_choice == 0, do: all_axes, else: Enum.take(all_axes, 2)), r_next}
      end

    Enum.reduce(axes_to_hit, {pol, r1}, fn ax, {p_acc, r_acc} ->
      k = Enum.at(state.axis_counts, ax)

      {ax_mut, r_next} =
        rand_mutate_axis(get_axis(p_acc, ax), k, delta_w, delta_t, r_acc, 0, state)

      {put_axis(p_acc, ax, ax_mut), r_next}
    end)
  end

  defp rand_mutate_axis({:leaf, c}, k, _delta_w, _delta_t, rng, cur_depth, state) do
    {mode, r1} = lcg_range(rng, 4)

    if mode == 0 or cur_depth >= state.max_tree_depth do
      {ci, r2} = lcg_range(r1, k)
      {{:leaf, ci}, r2}
    else
      {d, r2} = lcg_range(r1, state.num_dims)
      {sgn, r3} = lcg_range(r2, 2)
      w = if sgn == 0, do: state.scale, else: -state.scale
      {thr_k, r4} = lcg_range(r3, 7)
      thr = (thr_k - 3) * 4 * state.q_thr_unit
      {other, r5} = lcg_range(r4, k)
      c_alt = if other == c, do: rem(c + 1, k), else: other
      {{:branch, {[{d, w}], thr}, {:leaf, c_alt}, {:leaf, c}}, r5}
    end
  end

  defp rand_mutate_axis(
         {:branch, {terms, thr}, yes, no},
         k,
         delta_w,
         delta_t,
         rng,
         cur_depth,
         state
       ) do
    {mode, r1} = lcg_range(rng, 5)

    case mode do
      0 ->
        {d, r2} = lcg_range(r1, state.num_dims)
        {sgn, r3} = lcg_range(r2, 2)
        dw = if sgn == 0, do: delta_w, else: -delta_w
        w_map = Map.new(terms)
        nw = clamp_weight(Map.get(w_map, d, 0) + dw, state.scale)
        m2 = if nw == 0, do: Map.delete(w_map, d), else: Map.put(w_map, d, nw)

        terms2 =
          if map_size(m2) >= 1 and map_size(m2) <= @max_terms_per_feat,
            do: normalize_terms(m2),
            else: terms

        {{:branch, {terms2, thr}, yes, no}, r3}

      1 ->
        {sgn, r2} = lcg_range(r1, 2)
        dt = if sgn == 0, do: delta_t, else: -delta_t
        {{:branch, {terms, thr + dt}, yes, no}, r2}

      2 ->
        {d1, r2} = lcg_range(r1, state.num_dims)
        {d2, r3} = lcg_range(r2, state.num_dims)
        {s1, r4} = lcg_range(r3, 2)
        {s2, r5} = lcg_range(r4, 2)
        w_map = Map.new(terms)

        nw1 =
          clamp_weight(
            Map.get(w_map, d1, 0) + if(s1 == 0, do: delta_w, else: -delta_w),
            state.scale
          )

        m1 = if nw1 == 0, do: Map.delete(w_map, d1), else: Map.put(w_map, d1, nw1)

        nw2 =
          clamp_weight(Map.get(m1, d2, 0) + if(s2 == 0, do: delta_w, else: -delta_w), state.scale)

        m2 = if nw2 == 0, do: Map.delete(m1, d2), else: Map.put(m1, d2, nw2)

        terms2 =
          if map_size(m2) >= 1 and map_size(m2) <= @max_terms_per_feat,
            do: normalize_terms(m2),
            else: terms

        {{:branch, {terms2, thr}, yes, no}, r5}

      3 ->
        {side, r2} = lcg_range(r1, 2)

        if side == 0 do
          {y2, r3} = rand_mutate_axis(yes, k, delta_w, delta_t, r2, cur_depth + 1, state)
          {{:branch, {terms, thr}, y2, no}, r3}
        else
          {n2, r3} = rand_mutate_axis(no, k, delta_w, delta_t, r2, cur_depth + 1, state)
          {{:branch, {terms, thr}, yes, n2}, r3}
        end

      _ ->
        {{:branch, {terms, thr}, no, yes}, r1}
    end
  end

  defp mutate_axis({:leaf, c}, k, fail_obs, _delta_w, _delta_t, _full?, cur_depth, state) do
    flips = for c2 <- 0..(k - 1), c2 != c, do: {:leaf, c2}

    splits =
      if cur_depth < state.max_tree_depth do
        for d <- 0..(state.num_dims - 1),
            {c1, c2} <- ctor_pairs(k),
            thr <- [0, Enum.at(fail_obs, d, 0)] do
          {:branch, {[{d, state.scale}], thr}, {:leaf, c1}, {:leaf, c2}}
        end
        |> Enum.uniq()
      else
        []
      end

    flips ++ Enum.take(splits, 36)
  end

  defp mutate_axis(
         {:branch, feat, yes, no},
         k,
         fail_obs,
         delta_w,
         delta_t,
         full?,
         cur_depth,
         state
       ) do
    feat_muts =
      for f2 <- mutate_feat(feat, fail_obs, delta_w, delta_t, full?, state) do
        {:branch, f2, yes, no}
      end

    struct_muts =
      [{:branch, feat, no, yes}] ++
        case {yes, no} do
          {{:leaf, c1}, {:leaf, c2}} ->
            leaf_flips =
              for a <- 0..(k - 1), b <- 0..(k - 1), a != b, {a, b} != {c1, c2} do
                {:branch, feat, {:leaf, a}, {:leaf, b}}
              end

            mid_c = Enum.find(0..(k - 1), fn ci -> ci != c1 and ci != c2 end)

            deadbands =
              if not is_nil(mid_c) and cur_depth + 2 <= state.max_tree_depth do
                {terms, thr} = feat

                for eps <- [2 * state.q_thr_unit, 8 * state.q_thr_unit] do
                  {:branch, {terms, thr - eps}, {:leaf, c1},
                   {:branch, {terms, thr + eps}, {:leaf, mid_c}, {:leaf, c2}}}
                end
              else
                []
              end

            leaf_flips ++ deadbands

          _ ->
            []
        end

    child_muts =
      if full? do
        y_muts =
          case yes do
            {:branch, _, _, _} ->
              for y2 <-
                    mutate_axis(yes, k, fail_obs, delta_w, delta_t, false, cur_depth + 1, state)
                    |> Enum.take(12) do
                {:branch, feat, y2, no}
              end

            _ ->
              []
          end

        n_muts =
          case no do
            {:branch, _, _, _} ->
              for n2 <-
                    mutate_axis(no, k, fail_obs, delta_w, delta_t, false, cur_depth + 1, state)
                    |> Enum.take(12) do
                {:branch, feat, yes, n2}
              end

            _ ->
              []
          end

        y_muts ++ n_muts
      else
        []
      end

    feat_muts ++ struct_muts ++ child_muts
  end

  defp mutate_feat({terms, thr}, fail_obs, delta_w, delta_t, full?, state) do
    w_map = Map.new(terms)

    w_muts =
      for d <- 0..(state.num_dims - 1),
          s <- [1, -1] do
        cur = Map.get(w_map, d, 0)
        nw = clamp_weight(cur + s * delta_w, state.scale)
        m2 = if nw == 0, do: Map.delete(w_map, d), else: Map.put(w_map, d, nw)

        if map_size(m2) >= 1 and map_size(m2) <= @max_terms_per_feat do
          {normalize_terms(m2), thr}
        else
          nil
        end
      end
      |> Enum.reject(&is_nil/1)

    t_steps =
      if full?, do: [delta_t, -delta_t, 3 * delta_t, -3 * delta_t], else: [delta_t, -delta_t]

    t_muts = for dt <- t_steps, do: {terms, thr + dt}

    cex_val = eval_terms_approx(terms, fail_obs, state.scale)

    cex_t_muts =
      if full? do
        [
          {terms, cex_val + state.q_thr_unit},
          {terms, cex_val - state.q_thr_unit},
          {terms, div(thr + cex_val, 2)}
        ]
      else
        []
      end

    drop_muts =
      if length(terms) >= 2 do
        for {d, _} <- terms do
          {normalize_terms(Map.delete(w_map, d)), thr}
        end
      else
        []
      end

    (w_muts ++ t_muts ++ cex_t_muts ++ drop_muts) |> Enum.uniq()
  end

  defp tree_growth_mutations({:leaf, c}, k, fail_obs, depth, state)
       when depth < state.max_tree_depth do
    for d <- 0..(state.num_dims - 1),
        other <- 0..(k - 1),
        other != c,
        thr <- [0, Enum.at(fail_obs, d, 0)] do
      {:branch, {[{d, state.scale}], thr}, {:leaf, other}, {:leaf, c}}
    end
    |> Enum.uniq()
    |> Enum.take(18)
  end

  defp tree_growth_mutations({:branch, feat, yes, no}, k, fail_obs, depth, state)
       when depth < state.max_tree_depth do
    y_grows =
      for y2 <- tree_growth_mutations(yes, k, fail_obs, depth + 1, state) |> Enum.take(8) do
        {:branch, feat, y2, no}
      end

    n_grows =
      for n2 <- tree_growth_mutations(no, k, fail_obs, depth + 1, state) |> Enum.take(8) do
        {:branch, feat, yes, n2}
      end

    y_grows ++ n_grows
  end

  defp tree_growth_mutations(_, _, _, _, _), do: []

  defp clamp_weight(w, scale) do
    lim = 8 * scale
    max(-lim, min(lim, w))
  end

  defp normalize_terms(w_map) do
    w_map
    |> Enum.reject(fn {_d, w} -> w == 0 end)
    |> Enum.sort_by(&elem(&1, 0))
  end

  defp eval_terms_approx(terms, obs, scale) do
    Enum.reduce(terms, 0, fn {d, w}, acc ->
      x = Enum.at(obs, d, 0)
      acc + div(w * x, scale)
    end)
  end

  # --- Simplification / Pruning pass ------------------------------------------

  @doc false
  def prune_return_floor(ret_q40) when is_integer(ret_q40) do
    ret_q40 - div(abs(ret_q40), 100)
  end

  @doc false
  def prune_acceptable?(r, base_res) do
    r.min_steps >= base_res.min_steps and
      round(r.mean_steps * 1000) >= round(base_res.mean_steps * 1000) and
      r.min_return_q40 >= prune_return_floor(base_res.min_return_q40) and
      r.mean_return_q40 >= prune_return_floor(base_res.mean_return_q40)
  end

  @doc false
  def prune_policy_with_runner(runner, pol, verify_starts, target_horizon) do
    {:ok, base_eval} = HopperRunner.eval_batch(runner, [pol], verify_starts, target_horizon)
    [base_res] = base_eval.results

    state = %{
      runner: runner,
      num_axes: runner.num_axes,
      verify_starts: verify_starts,
      target_horizon: target_horizon,
      total_steps: base_eval.steps_executed,
      total_eval_ms: base_eval.elapsed_ms
    }

    {pruned, res, _st} = prune_policy(pol, base_res, state)
    {pruned, res}
  end

  defp prune_policy(pol, base_res, state) do
    do_prune(pol, base_res, base_res, state, 0)
  end

  defp do_prune(pol, cur_res, _orig_res, state, iter) when iter >= 3,
    do: {pol, cur_res, state}

  defp do_prune(pol, cur_res, orig_res, state, iter) do
    simplifications =
      for ax <- 0..(state.num_axes - 1), s <- simplify_axis(get_axis(pol, ax)) do
        put_axis(pol, ax, s)
      end
      |> Enum.uniq()
      |> Enum.reject(&(&1 == pol))
      |> Enum.take(18)

    if simplifications == [] do
      {pol, cur_res, state}
    else
      {:ok, ev} =
        HopperRunner.eval_batch(
          state.runner,
          simplifications,
          state.verify_starts,
          state.target_horizon
        )

      st2 = %{
        state
        | total_steps: state.total_steps + ev.steps_executed,
          total_eval_ms: state.total_eval_ms + ev.elapsed_ms
      }

      winner =
        Enum.zip(simplifications, ev.results)
        |> Enum.filter(fn {_p, r} ->
          prune_acceptable?(r, orig_res) and prune_acceptable?(r, cur_res)
        end)
        |> Enum.min_by(
          fn {p, r} ->
            {
              HopperRunner.policy_size(p),
              -r.min_steps,
              -round(r.mean_steps * 1000),
              -r.min_return_q40,
              -r.mean_return_q40
            }
          end,
          fn -> nil end
        )

      case winner do
        nil -> {pol, cur_res, st2}
        {p2, r2} -> do_prune(p2, r2, orig_res, st2, iter + 1)
      end
    end
  end

  defp simplify_axis({:leaf, _}), do: []

  defp simplify_axis({:branch, {terms, thr}, yes, no}) do
    collapse = [yes, no]

    drop_w =
      if length(terms) >= 2 do
        w_map = Map.new(terms)

        for {d, _} <- terms do
          {:branch, {normalize_terms(Map.delete(w_map, d)), thr}, yes, no}
        end
      else
        []
      end

    zero_thr =
      if thr != 0, do: [{:branch, {terms, 0}, yes, no}], else: []

    sub_y = for y2 <- simplify_axis(yes), do: {:branch, {terms, thr}, y2, no}
    sub_n = for n2 <- simplify_axis(no), do: {:branch, {terms, thr}, yes, n2}
    collapse ++ drop_w ++ zero_thr ++ sub_y ++ sub_n
  end

  # --- Evaluation & Ranking ---------------------------------------------------

  defp evaluate_candidates(state, []), do: {[], state}

  defp evaluate_candidates(state, pols) when length(pols) > 12 do
    screen_starts = Enum.uniq([hd(state.cex_starts), List.last(state.cex_starts)])
    screen_h = min(state.screen_h_hint, state.horizon)
    {:ok, ev1} = HopperRunner.eval_batch(state.runner, pols, screen_starts, screen_h)
    paired = Enum.zip(pols, ev1.results)

    top_safe =
      paired
      |> Enum.sort_by(fn {p, r} -> rank_key(p, r, screen_h) end)
      |> Enum.take(6)
      |> Enum.map(&elem(&1, 0))

    top_fast =
      paired
      |> Enum.filter(fn {_p, r} -> r.min_steps >= min(80, screen_h) end)
      |> Enum.sort_by(fn {_p, r} -> -r.mean_return_q40 / max(r.mean_steps, 1.0) end)
      |> Enum.take(4)
      |> Enum.map(&elem(&1, 0))

    top_pols = Enum.uniq(top_safe ++ top_fast)

    {:ok, ev2} = HopperRunner.eval_batch(state.runner, top_pols, state.cex_starts, state.horizon)

    st2 = %{
      state
      | total_steps: state.total_steps + ev1.steps_executed + ev2.steps_executed,
        total_eval_ms: state.total_eval_ms + ev1.elapsed_ms + ev2.elapsed_ms,
        considered: state.considered + length(pols)
    }

    {Enum.zip(top_pols, ev2.results), st2}
  end

  defp evaluate_candidates(state, pols) do
    {:ok, ev} = HopperRunner.eval_batch(state.runner, pols, state.cex_starts, state.horizon)

    st2 = %{
      state
      | total_steps: state.total_steps + ev.steps_executed,
        total_eval_ms: state.total_eval_ms + ev.elapsed_ms,
        considered: state.considered + length(pols)
    }

    {Enum.zip(pols, ev.results), st2}
  end

  defp rank_key(pol, res, horizon) do
    surv_capped = min(res.min_steps, horizon)

    {
      -surv_capped,
      -round(res.mean_steps * 1000),
      -res.min_return_q40,
      -res.mean_return_q40,
      HopperRunner.policy_size(pol)
    }
  end

  defp better_score?(r1, r2, horizon) do
    {min(r1.min_steps, horizon), r1.mean_steps, r1.min_return_q40, r1.mean_return_q40} >
      {min(r2.min_steps, horizon), r2.mean_steps, r2.min_return_q40, r2.mean_return_q40}
  end

  defp select_diverse_beam(scored, k, horizon) do
    sorted =
      scored
      |> Enum.uniq_by(&elem(&1, 0))
      |> Enum.sort_by(fn {p, r} -> rank_key(p, r, horizon) end)

    safe_slots = max(k - 3, 1)
    {head, tail} = Enum.split(sorted, min(2, safe_slots))

    safe_beam =
      Enum.reduce_while(tail, {head, MapSet.new(head, &policy_sig(elem(&1, 0)))}, fn {p, r},
                                                                                     {acc, sigs} ->
        if length(acc) >= safe_slots do
          {:halt, {acc, sigs}}
        else
          sig = policy_sig(p)

          if MapSet.member?(sigs, sig) do
            {:cont, {acc, sigs}}
          else
            {:cont, {acc ++ [{p, r}], MapSet.put(sigs, sig)}}
          end
        end
      end)
      |> elem(0)

    stones =
      sorted
      |> Enum.reject(fn item -> item in safe_beam end)
      |> Enum.filter(fn {_p, r} -> r.min_steps >= min(120, horizon) end)
      |> Enum.sort_by(fn {_p, r} ->
        {-r.mean_return_q40, -round(r.mean_return_q40 / max(r.mean_steps, 1.0))}
      end)
      |> Enum.take(max(k - length(safe_beam), 0))

    combined = safe_beam ++ stones

    if length(combined) < k do
      (combined ++ Enum.reject(sorted, fn item -> item in combined end)) |> Enum.take(k)
    else
      combined
    end
  end

  defp policy_sig({:q40_policy, axes}) do
    Enum.map(axes, &axis_sig/1)
  end

  defp axis_sig({:leaf, c}), do: {:l, c}

  defp axis_sig({:branch, {terms, _thr}, y, n}) do
    dims = Enum.map(terms, fn {d, w} -> {d, if(w < 0, do: -1, else: 1)} end)
    {:b, dims, axis_sig(y), axis_sig(n)}
  end

  defp get_axis({:q40_policy, axes}, idx), do: Enum.fetch!(axes, idx)

  defp put_axis({:q40_policy, axes}, idx, v) do
    {:q40_policy, List.replace_at(axes, idx, v)}
  end

  defp bounded_cartesian([], _limit), do: [[]]

  defp bounded_cartesian([head | tail], limit) do
    rest = bounded_cartesian(tail, limit)

    Stream.flat_map(head, fn h ->
      Stream.map(rest, fn t -> [h | t] end)
    end)
    |> Enum.take(limit)
  end

  # --- Deterministic low-discrepancy starts in book reset box -----------------

  defp build_init_box_starts(host, count) do
    origin = host.init_coords
    rad = host.init_radius_q40
    dims = host.state_dims

    if rad == 0 do
      [origin]
    else
      primes = first_primes(dims)

      corners = [
        offset_coords(origin, List.duplicate(rad, dims)),
        offset_coords(origin, List.duplicate(-rad, dims)),
        offset_coords(
          origin,
          Enum.map(0..(dims - 1), fn i -> if rem(i, 2) == 0, do: rad, else: -rad end)
        ),
        offset_coords(
          origin,
          Enum.map(0..(dims - 1), fn i -> if rem(i, 2) == 0, do: -rad, else: rad end)
        )
      ]

      haltons =
        for idx <- 1..max(count, 1) do
          offs =
            Enum.map(primes, fn base ->
              u = halton(idx, base)
              round((2.0 * u - 1.0) * rad)
            end)

          offset_coords(origin, offs)
        end

      ([origin] ++ corners ++ haltons) |> Enum.uniq() |> Enum.take(max(count, 1))
    end
  end

  defp offset_coords(origin, offs), do: Enum.zip_with(origin, offs, &+/2)

  defp first_primes(n) when n >= 1 do
    Stream.iterate(2, &(&1 + 1))
    |> Stream.filter(&prime?/1)
    |> Enum.take(n)
  end

  defp prime?(2), do: true
  defp prime?(n) when n < 2 or rem(n, 2) == 0, do: false

  defp prime?(n) do
    lim = trunc(:math.sqrt(n))
    not Enum.any?(3..lim//2, &(rem(n, &1) == 0))
  end

  defp halton(index, base), do: halton_loop(index, base, 1.0 / base, 0.0)
  defp halton_loop(0, _base, _f, acc), do: acc

  defp halton_loop(i, base, f, acc),
    do: halton_loop(div(i, base), base, f / base, acc + f * rem(i, base))

  # --- Elixir 0-ULP verification + branch witness discovery -------------------

  @doc false
  def verify_winner_on_elixir(host, best_pol, steps) do
    pol_term = host.encode_policy.(best_pol)
    s0 = host.init_state
    act0 = host.eval_policy_term.(pol_term, s0)

    # Run rollout on Muro-emitted Elixir and collect distinct visited actions.
    {cnt, ret, seen_states} =
      Enum.reduce_while(1..max(steps, 1), {s0, 0, 0, %{act0 => s0}}, fn _, {st, r_acc, c, seen} ->
        act = host.eval_policy_term.(pol_term, st)
        out = host.step_raw.(st, act)
        {st2, r_q40, h} = host.unpack_step_out.(out)
        r2 = r_acc + r_q40
        act2 = host.eval_policy_term.(pol_term, st2)
        seen2 = Map.put_new(seen, act2, st2)
        if h, do: {:cont, {st2, r2, c + 1, seen2}}, else: {:halt, {st2, r2, c, seen2}}
      end)
      |> then(fn {_st, r_acc, c, seen} -> {c, r_acc, seen} end)

    # Single-coordinate probe states around `init_coords` covering branch polarities.
    probe_states =
      for idx <- 0..(host.state_dims - 1), sgn <- [1, -1] do
        coords = List.update_at(host.init_coords, idx, &(&1 + sgn * host.scale))
        host.mk_state.(coords)
      end

    all_witness_map =
      Enum.reduce(probe_states, seen_states, fn st, acc ->
        Map.put_new(acc, host.eval_policy_term.(pol_term, st), st)
      end)

    branch_witnesses =
      all_witness_map
      |> Enum.reject(fn {act, _} -> act == act0 end)
      |> Enum.sort_by(fn {act, _} -> inspect(act) end)
      |> Enum.take(4)
      |> Enum.map(fn {act, st} ->
        {act, host.unpack_state.(st)}
      end)

    # Concrete 1-step dynamics witness state: nudge interior joint coords slightly
    # away from zero-anchored stops when applicable, otherwise use `init_coords`.
    # Handle both healthy and unhealthy outcomes cleanly without raising MatchError.
    witness_coords = choose_step1_witness_coords(host)
    witness_s = host.mk_state.(witness_coords)
    witness_act = host.eval_policy_term.(pol_term, witness_s)
    witness_out = host.step_raw.(witness_s, witness_act)
    {_wst2, witness_ret_q40, witness_healthy} = host.unpack_step_out.(witness_out)

    %{
      origin_steps: cnt,
      origin_ret: ret,
      origin_act0: act0,
      witness_coords: witness_coords,
      witness_healthy: witness_healthy,
      witness_ret_q40: witness_ret_q40,
      branch_witnesses: branch_witnesses
    }
  end

  defp choose_step1_witness_coords(host) do
    if host.state_dims >= 6 and host.init_radius_q40 > 0 and
         Enum.at(host.init_coords, 3) == 0 and Enum.at(host.init_coords, 4) == 0 do
      delta = round(0.05 * host.scale)

      host.init_coords
      |> List.update_at(3, &(&1 - delta))
      |> List.update_at(4, &(&1 - delta))
    else
      host.init_coords
    end
  end

  # --- Muro Policy Book Rendering & Checking ----------------------------------

  @doc """
  Human-readable summary of a synthesized Q40 `PolicyProg`.
  """
  def render_policy_comment(pol, host \\ nil)

  def render_policy_comment({:hopper_policy, pt, pl, pf}, host) do
    pol = Host.normalize_q40_policy({:hopper_policy, pt, pl, pf}, nil)
    render_policy_comment(pol, host)
  end

  def render_policy_comment({:q40_policy, axes}, nil) do
    axes
    |> Enum.with_index()
    |> Enum.map_join(", ", fn {prog, idx} ->
      "axis#{idx}=(#{render_axis_comment(prog, nil, nil, @default_scale)})"
    end)
  end

  def render_policy_comment({:q40_policy, axes}, %{mode: :q40} = host) do
    Enum.zip(axes, host.policy_schema.axes)
    |> Enum.map_join(", ", fn {prog, axis} ->
      "#{axis.name}=(#{render_axis_comment(prog, axis.ctors, host.dim_names, host.scale)})"
    end)
  end

  defp render_axis_comment({:leaf, idx}, nil, _dim_names, _scale), do: "c#{idx}"
  defp render_axis_comment({:leaf, idx}, ctors, _dim_names, _scale), do: Enum.fetch!(ctors, idx)

  defp render_axis_comment({:branch, {terms, thr}, yes, no}, ctors, dim_names, scale) do
    lhs =
      terms
      |> Enum.map_join(" + ", fn {d, w} ->
        dim_label = if dim_names, do: Enum.at(dim_names, d, "x#{d}"), else: "x#{d}"
        "#{format_q40_short(w, scale)}*#{dim_label}"
      end)

    "if #{lhs} < #{format_q40_short(thr, scale)} then #{render_axis_comment(yes, ctors, dim_names, scale)} else #{render_axis_comment(no, ctors, dim_names, scale)}"
  end

  defp format_q40_short(k, scale) do
    :io_lib.format("~.4f", [k / scale]) |> IO.iodata_to_binary()
  end

  @doc false
  def render_policy_book(host, anchor, {:q40_policy, axis_progs} = pol, stats, regen_cmd) do
    env_import = Path.relative_to(host.path, Path.expand(anchor))
    env_name = Path.basename(host.path)
    rust_stem = Path.basename(host.path, ".muro")
    ps = host.policy_schema
    ss = host.state_schema
    so = host.step_out_schema
    si = host.sint_schema

    regen_line =
      if is_binary(regen_cmd),
        do: "-- Regenerate with:\n--   #{regen_cmd}\n--\n",
        else: ""

    act0_muro = Map.fetch!(host.action_sources, stats.origin_act0)

    axis_defs =
      Enum.zip(axis_progs, ps.axes)
      |> Enum.map_join("\n\n", fn {prog, axis} ->
        def_name = "synthAxis#{axis.index}Prog"

        """
        def #{def_name} : run AxisProg :=
          #{render_axis_muro(prog, axis.ctors, ps, si)}
        """
        |> String.trim_trailing()
      end)

    axis_def_names = Enum.map_join(ps.axes, " ", fn axis -> "synthAxis#{axis.index}Prog" end)

    witness_defs =
      stats.branch_witnesses
      |> Enum.with_index(1)
      |> Enum.map_join("\n\n", fn {{act_val, coords}, idx} ->
        act_str = Map.fetch!(host.action_sources, act_val)

        """
        def policyWitnessState#{idx} : run #{ss.type} :=
          #{render_state_muro(coords, ss, si)}

        def policy-witness-#{idx}-eq : evidence {policy policyWitnessState#{idx} ≡ #{act_str} : Action} := refl
        """
        |> String.trim_trailing()
      end)

    witness_block = if witness_defs == "", do: "", else: "\n" <> witness_defs <> "\n"

    lifted_block = render_lifted_laws(host)
    summary_eq_block = render_summary_eq(host)
    summary_match_arm = render_step_out_match_arm(so)
    witness_wbool = if stats.witness_healthy, do: "wtrue", else: "wfalse"
    rad_str = format_q40_short(host.init_radius_q40, host.scale)

    """
    -- Synthesized state-feedback policy for #{env_name}.
    -- Method: Muro-only two-phase CEGIS with counterexample feedback over generic
    -- CSH-RL Feature Template Language linear half-space decision trees
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1),
    -- executed strictly on Muro-emitted Rust (`#{rust_stem}.rs`, verified 0 ULP vs Elixir).
    --
    -- Synthesized PolicyProg:
    --   #{render_policy_comment(pol, host)}
    -- Muro-only CEGIS verification (#{stats.verify_count} starts in [-#{rad_str}, #{rad_str}]^#{host.state_dims}, H=#{stats.target_horizon}):
    --   min_steps=#{stats.min_steps}, mean_steps=#{Float.round(stats.mean_steps, 2)}, min_return=#{Float.round(stats.min_return, 2)}, mean_return=#{Float.round(stats.mean_return, 2)}, mean_dx=#{Float.round(stats.mean_dx, 3)}
    -- Search throughput: #{stats.total_steps} Muro env steps in #{Float.round(stats.wall_ms / 1000.0, 2)} s (#{stats.steps_per_sec} steps/sec on #{stats.threads} threads, #{stats.considered} candidates, #{stats.cex_count} CEGIS starts).
    -- Honest certification scope: global #{host.num_dims}D box-CEGAR invariants and
    -- global CSH-RL CoindHomo optimality over all #{length(host.actions)} actions
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) are NOT
    -- formally proved here. All stated theorems below are formally proved at default
    -- fuel with zero axioms and zero holes.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.

    import "#{env_import}"

    #{axis_defs}

    def synthPolicyProg : run PolicyProg :=
      #{ps.prog_ctor} #{axis_def_names}

    -- Deployed policy: literally evaluates the synthesized PolicyProg term.
    def policy : run Π (+s : #{ss.type}) → Action :=
      λ (+s : #{ss.type}) → evalPolicy synthPolicyProg s

    -- Deployed closed-loop transition under the synthesized policy.
    def closedLoopStep : run Π (+s : #{ss.type}) → #{so.type} :=
      λ (+s : #{ss.type}) → stepWithProg synthPolicyProg s

    data StepSummary : Type where
      mkStepSummary : Π (+h : WBool) → Π (+r : SInt) → StepSummary

    def summaryHealthy : run Π (+x : StepSummary) → WBool :=
      λ (+x : StepSummary) →
        match x motive (λ _ → WBool)
        | mkStepSummary h _ => h

    def summaryReward : run Π (+x : StepSummary) → SInt :=
      λ (+x : StepSummary) →
        match x motive (λ _ → SInt)
        | mkStepSummary _ r => r

    def closedLoopSummary : run Π (+s : #{ss.type}) → StepSummary :=
      λ (+s : #{ss.type}) →
        match closedLoopStep s motive (λ _ → StepSummary)
        | #{summary_match_arm} => mkStepSummary h rew

    -- -------------------------------------------------------------------------
    -- Checked Formal Evidence (Zero Axioms, Zero Holes, Default Fuel)
    -- -------------------------------------------------------------------------

    def policy-eq-eval : evidence Π (+s : #{ss.type}) →
                                  {policy s ≡ evalPolicy synthPolicyProg s : Action} :=
      λ (+s : #{ss.type}) → refl

    def closedLoop-eq-step : evidence Π (+s : #{ss.type}) →
                                      {closedLoopStep s ≡ step s (policy s) : #{so.type}} :=
      λ (+s : #{ss.type}) → refl
    #{lifted_block}#{summary_eq_block}
    -- Direct Muro-kernel-checked policy evaluation witnesses (checked at default fuel):
    -- `origin-action-eq` and `policy-witness-*-eq` depend only on `policy`.
    def origin-action-eq : evidence {policy #{host.init_state_name} ≡ #{act0_muro} : Action} := refl
    #{witness_block}
    -- Direct Muro-kernel-checked 1-step closed-loop dynamics witness (checked at default
    -- fuel): depends directly on both `policy` and `step`.
    def stepWitnessState : run #{ss.type} :=
      #{render_state_muro(stats.witness_coords, ss, si)}

    def witness-step1-summary-eq : evidence
        {closedLoopSummary stepWitnessState ≡ mkStepSummary #{witness_wbool} #{render_sint_muro(stats.witness_ret_q40, si)} : StepSummary} := refl
    """
  end

  defp render_step_out_match_arm(so) do
    binders =
      0..2
      |> Enum.map(fn idx ->
        cond do
          idx == so.reward_idx -> "rew"
          idx == so.healthy_idx -> "h"
          true -> "_"
        end
      end)
      |> Enum.join(" ")

    "#{so.ctor} #{binders}"
  end

  defp render_summary_eq(host) do
    so = host.step_out_schema
    ss = host.state_schema

    if so.reward_fn && so.healthy_fn do
      arm_pat = "#{so.ctor} _ _ _"
      match_arm = render_step_out_match_arm(so)

      """

      def closedLoopSummary-eq : evidence
          Π (+s : #{ss.type}) →
          {closedLoopSummary s
           ≡ mkStepSummary (#{so.healthy_fn} (closedLoopStep s)) (#{so.reward_fn} (closedLoopStep s)) : StepSummary} :=
        λ (+s : #{ss.type}) →
          match closedLoopStep s
            motive (λ out →
              {match out motive (λ _ → StepSummary)
               | #{match_arm} => mkStepSummary h rew
               ≡ mkStepSummary (#{so.healthy_fn} out) (#{so.reward_fn} out) : StepSummary})
          | #{arm_pat} => refl
      """
    else
      ""
    end
  end

  defp render_lifted_laws(host) do
    ss = host.state_schema

    host.lifting_laws
    |> Enum.map_join("", fn law ->
      rewritten =
        law.codomain
        |> subst_named_var(law.p_var, {:var, "synthPolicyProg"})
        |> rewrite_closed_loop_calls(law.s_var)

      """

      def closedLoop-#{law.suffix} : evidence
          Π (+#{law.s_var} : #{ss.type}) →
          #{render_surface_term(rewritten)} :=
        λ (+#{law.s_var} : #{ss.type}) → #{law.name} synthPolicyProg #{law.s_var}
      """
    end)
  end

  defp subst_named_var({:var, v}, v, repl), do: repl

  defp subst_named_var({:app, f, a}, v, repl),
    do: {:app, subst_named_var(f, v, repl), subst_named_var(a, v, repl)}

  defp subst_named_var({:idt, ty, l, r}, v, repl),
    do:
      {:idt, subst_named_var(ty, v, repl), subst_named_var(l, v, repl),
       subst_named_var(r, v, repl)}

  defp subst_named_var({:word, op, args}, v, repl) when is_list(args),
    do: {:word, op, Enum.map(args, &subst_named_var(&1, v, repl))}

  defp subst_named_var({:su, t}, v, repl), do: {:su, subst_named_var(t, v, repl)}
  defp subst_named_var(other, _v, _repl), do: other

  defp rewrite_closed_loop_calls(
         {:app, {:app, {:var, "stepWithProg"}, {:var, "synthPolicyProg"}}, {:var, s}},
         s
       ),
       do: {:app, {:var, "closedLoopStep"}, {:var, s}}

  defp rewrite_closed_loop_calls(
         {:app, {:app, {:var, "evalPolicy"}, {:var, "synthPolicyProg"}}, {:var, s}},
         s
       ),
       do: {:app, {:var, "policy"}, {:var, s}}

  defp rewrite_closed_loop_calls({:app, f, a}, s),
    do: {:app, rewrite_closed_loop_calls(f, s), rewrite_closed_loop_calls(a, s)}

  defp rewrite_closed_loop_calls({:idt, ty, l, r}, s),
    do:
      {:idt, rewrite_closed_loop_calls(ty, s), rewrite_closed_loop_calls(l, s),
       rewrite_closed_loop_calls(r, s)}

  defp rewrite_closed_loop_calls({:word, op, args}, s) when is_list(args),
    do: {:word, op, Enum.map(args, &rewrite_closed_loop_calls(&1, s))}

  defp rewrite_closed_loop_calls(other, _s), do: other

  defp render_surface_term(term), do: render_surface(term, :top)

  defp render_surface({:var, name}, _ctx), do: name
  defp render_surface(:ze, _ctx), do: "0"
  defp render_surface(:nat, _ctx), do: "Nat"
  defp render_surface({:nat, n}, _ctx) when is_integer(n), do: Integer.to_string(n)

  defp render_surface({:su, t}, ctx) do
    case peel_nat(t, 1) do
      {:ok, n} -> Integer.to_string(n)
      :error -> wrap_arg(ctx, "suc #{render_surface(t, :arg)}")
    end
  end

  defp render_surface({:idt, ty, l, r}, _ctx) do
    "{#{render_surface(l, :top)} ≡ #{render_surface(r, :top)} : #{render_surface(ty, :top)}}"
  end

  defp render_surface({:app, f, a}, ctx) do
    {head, args} = peel_app(f, [a])
    text = Enum.map_join([head | args], " ", &render_surface(&1, :arg))
    wrap_arg(ctx, text)
  end

  defp render_surface({:word, op, []}, _ctx), do: word_surface_head(op)

  defp render_surface({:word, {:of, kind}, [nat: n]}, ctx) when is_integer(n) do
    wrap_arg(ctx, "#{word_surface_head({:of, kind})} #{n}")
  end

  defp render_surface({:word, op, args}, ctx) when is_list(args) do
    text =
      [word_surface_head(op) | Enum.map(args, &render_surface(&1, :arg))]
      |> Enum.join(" ")

    wrap_arg(ctx, text)
  end

  defp peel_app({:app, f, a}, acc), do: peel_app(f, [a | acc])
  defp peel_app(head, acc), do: {head, acc}

  defp peel_nat(:ze, acc), do: {:ok, acc}
  defp peel_nat({:su, t}, acc), do: peel_nat(t, acc + 1)
  defp peel_nat(_, _acc), do: :error

  defp wrap_arg(:arg, text), do: "(#{text})"
  defp wrap_arg(:top, text), do: text

  defp word_surface_head({:ty, :u8}), do: "U8"
  defp word_surface_head({:ty, :u32}), do: "U32"
  defp word_surface_head({:ty, :u64}), do: "U64"
  defp word_surface_head({:of, :u8}), do: "toU8"
  defp word_surface_head({:of, :u32}), do: "toU32"
  defp word_surface_head({:of, :u64}), do: "toU64"
  defp word_surface_head({:of, :i64}), do: "toI64"
  defp word_surface_head(:ton), do: "toNat"
  defp word_surface_head(:add), do: "addi"
  defp word_surface_head(:sub), do: "subi"
  defp word_surface_head(:mul), do: "muli"
  defp word_surface_head(:eq), do: "eqi"
  defp word_surface_head(:lt), do: "lti"
  defp word_surface_head(:le), do: "lei"
  defp word_surface_head(:bool), do: "WBool"
  defp word_surface_head(true), do: "wtrue"
  defp word_surface_head(false), do: "wfalse"

  defp render_state_muro(coords, ss, si) do
    {parts_rev, []} =
      Enum.reduce(ss.fields, {[], coords}, fn
        :sint, {acc, [c | rest]} ->
          {[render_sint_muro(c, si) | acc], rest}

        {:vec, _vty, vctor, _vatom, _unb, n}, {acc, rest} ->
          {chunk, tail} = Enum.split(rest, n)
          vec_str = "(#{vctor} " <> Enum.map_join(chunk, " ", &render_sint_muro(&1, si)) <> ")"
          {[vec_str | acc], tail}

        :u64, {acc, rest} ->
          {["(toU64 0)" | acc], rest}

        :nat, {acc, rest} ->
          {["0" | acc], rest}
      end)

    "#{ss.ctor} " <> Enum.join(Enum.reverse(parts_rev), " ")
  end

  defp render_axis_muro({:leaf, idx}, ctors, ps, _si) do
    "(#{ps.leaf_ctor} #{Enum.fetch!(ctors, idx)})"
  end

  defp render_axis_muro({:branch, {terms, thr}, yes, no}, ctors, ps, si) do
    "(#{ps.branch_ctor} (#{ps.feat_ctor} #{render_terms_muro(terms, ps, si)} #{render_sint_muro(thr, si)}) #{render_axis_muro(yes, ctors, ps, si)} #{render_axis_muro(no, ctors, ps, si)})"
  end

  defp render_terms_muro([], ps, _si), do: ps.nil_ctor

  defp render_terms_muro([{d, w} | rest], ps, si) do
    "(#{ps.cons_ctor} #{d} #{render_sint_muro(w, si)} #{render_terms_muro(rest, ps, si)})"
  end

  defp render_sint_muro(k, si) when k >= 0, do: "(#{si.ctor} wfalse (toU64 #{k}))"
  defp render_sint_muro(k, si) when k < 0, do: "(#{si.ctor} wtrue (toU64 #{-k}))"

  defp check_rendered_book(book_text, anchor, checker, fuel) do
    case Muro.Synth.Book.check(book_text, anchor, fn tmp_path ->
           checker.(tmp_path, fuel)
         end) do
      {:error, :storage, msg} ->
        {:error, :storage, msg}

      result when result == :ok or (is_tuple(result) and elem(result, 0) == :ok) ->
        :ok

      {:error, msg} ->
        {:error, :book, format_reason(msg)}
    end
  end

  defp format_reason(msg) when is_binary(msg), do: msg
  defp format_reason(other), do: inspect(other)

  defp format_report_lines(host, pol, stats, cex_log) do
    rad_str = format_q40_short(host.init_radius_q40, host.scale)

    [
      "q40 CEGIS (Muro-only Rust runner, 0 ULP vs Elixir): #{render_policy_comment(pol, host)}",
      "  verify (#{stats.verify_count} starts in [-#{rad_str}, #{rad_str}]^#{host.state_dims}, H=#{stats.target_horizon}): " <>
        "min_steps=#{stats.min_steps}, mean_steps=#{Float.round(stats.mean_steps, 2)}, " <>
        "min_return=#{Float.round(stats.min_return, 2)}, mean_return=#{Float.round(stats.mean_return, 2)}, " <>
        "mean_dx=#{Float.round(stats.mean_dx, 3)}",
      "  throughput: #{stats.total_steps} Muro env steps in #{Float.round(stats.wall_ms / 1000.0, 2)} s " <>
        "(#{stats.steps_per_sec} steps/sec on #{stats.threads} threads, #{stats.considered} candidates, " <>
        "#{stats.rounds} rounds, #{length(cex_log)} counterexamples added)",
      "  checked Muro policy book: zero axioms, zero holes (default fuel); " <>
        "global #{host.num_dims}D CoindHomo optimality not proved (honest stop; see book header)"
    ]
  end
end
