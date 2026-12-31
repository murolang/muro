defmodule Muro.Synth.Numeric.HopperCegis do
  @moduledoc false

  # Pure Muro-only two-phase CEGIS synthesizer for Q40 MuJoCo-faithful Hopper-v5
  # (`examples/rl_hopper_numeric.muro`).
  #
  # Searches factored 3-axis decision-tree policies (`PolicyProg` over generic
  # CSH-RL Feature Template Language linear half-space features `LinFeat`,
  # https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) using ONLY
  # Muro's own emitted Rust binary (`Muro.Synth.Numeric.HopperRunner`, verified
  # 0-ULP bit-exact against Muro-emitted Elixir). Zero external simulators, zero
  # Python/NumPy/RL libraries, and zero hand-seeded control rules.
  #
  # Two-phase CEGIS curriculum:
  #   * Phase 1 (H = 250): discovers vigorous forward-progress state-feedback
  #     gaits alongside safe standing controllers via single- and multi-axis
  #     generic FTL mutations.
  #   * Phase 2 (H = 250 -> 500 -> 1000): escalates the diverse beam to full
  #     1000-step horizon with CEGIS counterexample feedback over 32 starts in
  #     MuJoCo's [-0.005, 0.005]^12 reset box, optimizing worst-case survival
  #     first and forward return second.

  alias Muro.Synth.Numeric.HopperRunner

  @scale 1_099_511_627_776
  @init_z_u 1_374_389_534_720
  # MuJoCo Hopper-v5 reset_noise_scale = 0.005 in Q40: round(0.005 * 2^40)
  @init_radius_q40 5_497_558_139
  @q_weight_unit div(@scale, 16)
  @q_thr_unit div(@scale, 64)
  @max_terms_per_feat 6
  @max_tree_depth 2
  @default_beam_size 8
  @default_max_ms 330_000
  @default_phase1_ms 85_000
  @default_max_rounds 100
  @default_horizon 1000
  @default_threads 2
  @dim_names ~w(z_rel rooty q_thigh q_leg q_foot vx vz w_rooty v_thigh v_leg v_foot)

  @doc """
  Run pure Muro-only CEGIS policy synthesis on a Q40 Hopper numeric book.
  """
  def run(path, opts \\ []) when is_binary(path) and is_list(opts) do
    t0 = System.monotonic_time(:millisecond)
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    anchor = Keyword.get(opts, :anchor, Path.dirname(Path.expand(path)))
    regen_cmd = Keyword.get(opts, :regen_cmd)
    checker = Keyword.get(opts, :checker, fn file, f -> Muro.check_file(file, fuel: f) end)
    target_horizon = Keyword.get(opts, :horizon, @default_horizon)
    max_rounds = Keyword.get(opts, :max_rounds, @default_max_rounds)
    max_ms = Keyword.get(opts, :max_ms, @default_max_ms)
    phase1_ms = Keyword.get(opts, :phase1_ms, min(@default_phase1_ms, div(max_ms, 3)))
    beam_size = Keyword.get(opts, :beam_size, @default_beam_size)
    threads = Keyword.get(opts, :threads, @default_threads)
    verify_count = Keyword.get(opts, :verify_starts, 32)

    hopper_book = resolve_hopper_book(path)

    case HopperRunner.start(hopper_book, threads: threads, verify_elixir: true) do
      {:error, msg} ->
        {:error, :storage, msg}

      {:ok, runner} ->
        try do
          do_cegis(
            runner,
            path,
            anchor,
            regen_cmd,
            checker,
            fuel,
            target_horizon,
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

  defp resolve_hopper_book(numeric_path) do
    dir = Path.dirname(Path.expand(numeric_path))
    sibling = Path.join(dir, "rl_hopper.muro")
    if File.regular?(sibling), do: sibling, else: Path.expand(numeric_path)
  end

  defp do_cegis(
         runner,
         numeric_path,
         anchor,
         regen_cmd,
         checker,
         fuel,
         target_horizon,
         max_rounds,
         max_ms,
         phase1_ms,
         beam_size,
         verify_count,
         t0
       ) do
    all_verify = build_init_box_starts(verify_count)
    initial_cex = Enum.take(all_verify, min(4, length(all_verify)))
    phase1_h = min(250, target_horizon)

    state0 = %{
      runner: runner,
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
      best_verified_ret: -1_000_000 * @scale,
      screen_h_hint: 160,
      last_verify_min_steps: 0
    }

    # Stage 1: Evaluate all 27 constant policies (zero domain knowledge).
    const_pols =
      for t0_a <- [-1, 0, 1], t1_a <- [-1, 0, 1], t2_a <- [-1, 0, 1] do
        {:hopper_policy, {:leaf, t0_a}, {:leaf, t1_a}, {:leaf, t2_a}}
      end

    {scored_consts, st1} = evaluate_candidates(state0, const_pols)
    top_consts = scored_consts |> select_diverse_beam(3, phase1_h)

    # Stage 2: Exhaustive generic 1-feature single-axis sweep from top constant seeds
    # plus deterministic generic 3-axis random FTL seeds (100% domain-agnostic).
    axis_sweeps =
      top_consts
      |> Enum.flat_map(fn {pol, _res} -> single_feature_sweep(pol) end)
      |> Enum.uniq()
      |> Enum.take(180)

    multi_seeds = generic_multi_axis_seeds(120, 202_601)
    {scored_seeds, st2} = evaluate_candidates(st1, Enum.uniq(axis_sweeps ++ multi_seeds))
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

    {best_pol_raw, _best_vres_raw} =
      Enum.zip(top_final_pols, final_eval.results)
      |> Enum.min_by(fn {p, r} -> rank_key(p, r, target_horizon) end)

    st4b = %{
      st4
      | total_steps: st4.total_steps + final_eval.steps_executed,
        total_eval_ms: st4.total_eval_ms + final_eval.elapsed_ms
    }

    # Stage 4: Compact simplification / pruning pass preserving survival and >= 99% return.
    {best_pol, st5} = prune_policy(best_pol_raw, st4b)

    {:ok, verify_eval} =
      HopperRunner.eval_batch(runner, [best_pol], all_verify, target_horizon)

    [verify_res] = verify_eval.results
    total_steps = st5.total_steps + verify_eval.steps_executed
    total_eval_ms = st5.total_eval_ms + verify_eval.elapsed_ms
    total_wall_ms = max(System.monotonic_time(:millisecond) - t0, 1)
    sps = round(total_steps * 1000 / max(total_eval_ms, 1))

    # Cross-check winning policy on Muro-emitted Elixir for 0-ULP confirmation
    # and extract branch-covering concrete witness states.
    elixir_check =
      verify_winner_on_elixir(runner.book_path, best_pol, min(5, target_horizon))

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
      min_return: verify_res.min_return_q40 / @scale,
      mean_return: verify_res.mean_return_q40 / @scale,
      min_dx: verify_res.min_dx_q40 / @scale,
      mean_dx: verify_res.mean_dx_q40 / @scale,
      all_survived: verify_res.all_survived,
      origin_act0: elixir_check.origin_act0,
      origin_5_steps: elixir_check.origin_steps,
      origin_5_ret: elixir_check.origin_ret / @scale,
      flex_step1_ret_q40: elixir_check.flex_step1_ret_q40,
      branch_witnesses: elixir_check.branch_witnesses,
      threads: runner.threads
    }

    book_text = render_policy_book(numeric_path, anchor, best_pol, stats, regen_cmd)

    case check_rendered_book(book_text, anchor, checker, fuel) do
      :ok ->
        lines = format_report_lines(best_pol, stats, st5.cex_log)

        {:ok,
         %{
           status: :policy,
           program: best_pol,
           book: book_text,
           versions: [st5.considered, 1],
           cex: Enum.reverse(st5.cex_log),
           certificate: nil,
           considered: st5.considered,
           enum_ms: total_wall_ms,
           lines: lines
         }}

      {:error, check_err} ->
        {:error, :book, "synthesized Hopper policy book failed Muro check:\n#{check_err}"}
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

    if elapsed >= phase_limit do
      {beam, %{state | rounds_run: round - 1}}
    else
      delta_w = Enum.at([16, 8, 4, 2, 1, 8, 4, 2, 1], rem(round - 1, 9)) * @q_weight_unit
      delta_t = Enum.at([32, 16, 8, 4, 2, 1, 8, 4, 2], rem(round - 1, 9)) * @q_thr_unit
      axis_focus = rem(round - 1, 3)

      # Adaptive screening horizon: always look at least 150 steps past the
      # current champion's failure point so CEGIS sees survival improvements.
      {champ_now, champ_now_res} = hd(beam)
      _ = champ_now
      dyn_screen_h = min(state.horizon, max(160, champ_now_res.min_steps + 150))
      state = %{state | screen_h_hint: dyn_screen_h}

      cands =
        build_round_candidates(beam, round, axis_focus, delta_w, delta_t, prev_gains)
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
            carrier: elem(cex_start, 0) ++ elem(cex_start, 1),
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

  defp single_feature_sweep(pol) do
    for axis_idx <- 0..2,
        dim <- 0..10,
        sign <- [1, -1],
        {t1, t2} <- [{-1, 1}, {1, -1}, {-1, 0}, {0, 1}] do
      feat = {[{dim, sign * @scale}], 0}
      put_axis(pol, axis_idx, {:branch, feat, {:leaf, t1}, {:leaf, t2}})
    end
  end

  # Deterministic, domain-agnostic multi-axis linear FTL policies (each joint
  # gets a 1- or 2-term linear half-space over the 11 centered observations).
  defp generic_multi_axis_seeds(count, seed0) do
    {pols, _} =
      Enum.map_reduce(1..count, seed0, fn _, rng ->
        {pt, r1} = rand_axis_prog(rng)
        {pl, r2} = rand_axis_prog(r1)
        {pf, r3} = rand_axis_prog(r2)
        {{:hopper_policy, pt, pl, pf}, r3}
      end)

    Enum.uniq(pols)
  end

  defp rand_axis_prog(rng) do
    {k, r1} = lcg_range(rng, 4)

    if k == 0 do
      {ti, r2} = lcg_range(r1, 3)
      {{:leaf, ti - 1}, r2}
    else
      {n_terms, r2} = lcg_range(r1, 2)
      {terms, r3} = rand_terms(n_terms + 1, r2, %{})
      {thr_k, r4} = lcg_range(r3, 9)
      thr = (thr_k - 4) * 4 * @q_thr_unit
      {pair_i, r5} = lcg_range(r4, 4)
      {t1, t2} = Enum.at([{-1, 1}, {1, -1}, {-1, 0}, {0, 1}], pair_i)
      {{:branch, {normalize_terms(terms), thr}, {:leaf, t1}, {:leaf, t2}}, r5}
    end
  end

  defp rand_terms(0, rng, acc), do: {acc, rng}

  defp rand_terms(n, rng, acc) do
    {d, r1} = lcg_range(rng, 11)
    {wi, r2} = lcg_range(r1, 6)
    w = Enum.at([-2, -1, -1, 1, 1, 2], wi) * @scale
    rand_terms(n - 1, r2, Map.put(acc, d, w))
  end

  defp lcg_next(s), do: rem(s * 1_103_515_245 + 12_345, 2_147_483_648)

  defp lcg_range(s, n) do
    s2 = lcg_next(s)
    {rem(div(s2, 65_536), n), s2}
  end

  defp build_round_candidates(beam, round, axis_focus, delta_w, delta_t, prev_gains) do
    {champ_pol, champ_res} = hd(beam)

    # 1. Single-axis mutations on the champion across all 3 joints.
    champ_muts =
      for ax <- 0..2,
          mut <-
            mutate_axis(get_axis(champ_pol, ax), champ_res.fail_obs_q40, delta_w, delta_t, true)
            |> Enum.take(18) do
        put_axis(champ_pol, ax, mut)
      end

    # 2. Focused single-axis mutations on diverse beam members (including fast stepping stones).
    other_muts =
      beam
      |> Enum.slice(1, 5)
      |> Enum.flat_map(fn {pol, res} ->
        for mut <-
              mutate_axis(get_axis(pol, axis_focus), res.fail_obs_q40, delta_w, delta_t, false)
              |> Enum.take(10) do
          put_axis(pol, axis_focus, mut)
        end
      end)

    # 3. Simultaneous multi-axis generic FTL perturbations (lets hip/knee/ankle co-adapt!).
    {joint_muts, _} =
      Enum.map_reduce(1..24, 10_007 * round + 37, fn idx, rng ->
        {base_pol, _} = Enum.at(beam, rem(idx - 1, length(beam)))
        perturb_multi_axis(base_pol, delta_w, delta_t, rng)
      end)

    # 4. Cross-axis recombination across beam + previous-round improving policies.
    pool = (Enum.map(beam, &elem(&1, 0)) ++ prev_gains) |> Enum.uniq()
    th_pool = pool |> Enum.map(&get_axis(&1, 0)) |> Enum.uniq() |> Enum.take(4)
    lg_pool = pool |> Enum.map(&get_axis(&1, 1)) |> Enum.uniq() |> Enum.take(4)
    ft_pool = pool |> Enum.map(&get_axis(&1, 2)) |> Enum.uniq() |> Enum.take(4)

    recomb =
      for pt <- th_pool, pl <- lg_pool, pf <- ft_pool do
        {:hopper_policy, pt, pl, pf}
      end
      |> Enum.take(24)

    # 5. Periodic tree growth (depth 1 -> depth 2).
    deep_muts =
      if rem(round, 3) == 0 do
        for ax <- 0..2,
            mut <-
              tree_growth_mutations(get_axis(champ_pol, ax), champ_res.fail_obs_q40, 0)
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

  defp perturb_multi_axis(pol, delta_w, delta_t, rng) do
    # Mutate 2 or 3 axes simultaneously using generic FTL weight/threshold/split edits.
    {n_axes, r1} = lcg_range(rng, 2)
    axes_to_hit = if n_axes == 0, do: [0, 1, 2], else: Enum.take([0, 1, 2], 2)

    Enum.reduce(axes_to_hit, {pol, r1}, fn ax, {p_acc, r_acc} ->
      {ax_mut, r_next} = rand_mutate_axis(get_axis(p_acc, ax), delta_w, delta_t, r_acc)
      {put_axis(p_acc, ax, ax_mut), r_next}
    end)
  end

  defp rand_mutate_axis({:leaf, t}, _delta_w, _delta_t, rng) do
    {mode, r1} = lcg_range(rng, 4)

    if mode == 0 do
      {ti, r2} = lcg_range(r1, 3)
      {{:leaf, ti - 1}, r2}
    else
      {d, r2} = lcg_range(r1, 11)
      {sgn, r3} = lcg_range(r2, 2)
      w = if sgn == 0, do: @scale, else: -@scale
      {thr_k, r4} = lcg_range(r3, 7)
      thr = (thr_k - 3) * 4 * @q_thr_unit
      {other_i, r5} = lcg_range(r4, 3)
      other = other_i - 1
      t_alt = if other == t, do: rem(t + 2, 3) - 1, else: other
      {{:branch, {[{d, w}], thr}, {:leaf, t_alt}, {:leaf, t}}, r5}
    end
  end

  defp rand_mutate_axis({:branch, {terms, thr}, yes, no}, delta_w, delta_t, rng) do
    {mode, r1} = lcg_range(rng, 5)

    case mode do
      0 ->
        # Perturb one random weight dimension
        {d, r2} = lcg_range(r1, 11)
        {sgn, r3} = lcg_range(r2, 2)
        dw = if sgn == 0, do: delta_w, else: -delta_w
        w_map = Map.new(terms)
        nw = clamp_weight(Map.get(w_map, d, 0) + dw)
        m2 = if nw == 0, do: Map.delete(w_map, d), else: Map.put(w_map, d, nw)

        terms2 =
          if map_size(m2) >= 1 and map_size(m2) <= @max_terms_per_feat,
            do: normalize_terms(m2),
            else: terms

        {{:branch, {terms2, thr}, yes, no}, r3}

      1 ->
        # Perturb threshold
        {sgn, r2} = lcg_range(r1, 2)
        dt = if sgn == 0, do: delta_t, else: -delta_t
        {{:branch, {terms, thr + dt}, yes, no}, r2}

      2 ->
        # Perturb 2 weights simultaneously
        {d1, r2} = lcg_range(r1, 11)
        {d2, r3} = lcg_range(r2, 11)
        {s1, r4} = lcg_range(r3, 2)
        {s2, r5} = lcg_range(r4, 2)
        w_map = Map.new(terms)
        nw1 = clamp_weight(Map.get(w_map, d1, 0) + if(s1 == 0, do: delta_w, else: -delta_w))
        m1 = if nw1 == 0, do: Map.delete(w_map, d1), else: Map.put(w_map, d1, nw1)
        nw2 = clamp_weight(Map.get(m1, d2, 0) + if(s2 == 0, do: delta_w, else: -delta_w))
        m2 = if nw2 == 0, do: Map.delete(m1, d2), else: Map.put(m1, d2, nw2)

        terms2 =
          if map_size(m2) >= 1 and map_size(m2) <= @max_terms_per_feat,
            do: normalize_terms(m2),
            else: terms

        {{:branch, {terms2, thr}, yes, no}, r5}

      3 ->
        # Swap or mutate a child leaf
        {side, r2} = lcg_range(r1, 2)

        if side == 0 do
          {y2, r3} = rand_mutate_axis(yes, delta_w, delta_t, r2)
          {{:branch, {terms, thr}, y2, no}, r3}
        else
          {n2, r3} = rand_mutate_axis(no, delta_w, delta_t, r2)
          {{:branch, {terms, thr}, yes, n2}, r3}
        end

      _ ->
        {{:branch, {terms, thr}, no, yes}, r1}
    end
  end

  defp mutate_axis({:leaf, t}, fail_obs, _delta_w, _delta_t, _full?) do
    flips = for t2 <- [-1, 0, 1], t2 != t, do: {:leaf, t2}

    splits =
      for d <- 0..10,
          {t1, t2} <- [{-1, 1}, {1, -1}, {-1, 0}, {0, 1}],
          thr <- [0, Enum.at(fail_obs, d, 0)] do
        {:branch, {[{d, @scale}], thr}, {:leaf, t1}, {:leaf, t2}}
      end
      |> Enum.uniq()

    flips ++ Enum.take(splits, 36)
  end

  defp mutate_axis({:branch, feat, yes, no}, fail_obs, delta_w, delta_t, full?) do
    feat_muts =
      for f2 <- mutate_feat(feat, fail_obs, delta_w, delta_t, full?) do
        {:branch, f2, yes, no}
      end

    struct_muts =
      [{:branch, feat, no, yes}] ++
        case {yes, no} do
          {{:leaf, t1}, {:leaf, t2}} ->
            leaf_flips =
              for a <- [-1, 0, 1], b <- [-1, 0, 1], a != b, {a, b} != {t1, t2} do
                {:branch, feat, {:leaf, a}, {:leaf, b}}
              end

            deadbands =
              if t1 != 0 and t2 != 0 do
                {terms, thr} = feat

                for eps <- [2 * @q_thr_unit, 8 * @q_thr_unit] do
                  {:branch, {terms, thr - eps}, {:leaf, t1},
                   {:branch, {terms, thr + eps}, {:leaf, 0}, {:leaf, t2}}}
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
              for y2 <- mutate_axis(yes, fail_obs, delta_w, delta_t, false) |> Enum.take(12) do
                {:branch, feat, y2, no}
              end

            _ ->
              []
          end

        n_muts =
          case no do
            {:branch, _, _, _} ->
              for n2 <- mutate_axis(no, fail_obs, delta_w, delta_t, false) |> Enum.take(12) do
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

  defp mutate_feat({terms, thr}, fail_obs, delta_w, delta_t, full?) do
    w_map = Map.new(terms)

    w_muts =
      for d <- 0..10,
          s <- [1, -1] do
        cur = Map.get(w_map, d, 0)
        nw = clamp_weight(cur + s * delta_w)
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

    cex_val = eval_terms_approx(terms, fail_obs)

    cex_t_muts =
      if full? do
        [
          {terms, cex_val + @q_thr_unit},
          {terms, cex_val - @q_thr_unit},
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

  defp tree_growth_mutations({:leaf, t}, fail_obs, depth) when depth < @max_tree_depth do
    for d <- 0..10,
        other <- [-1, 0, 1],
        other != t,
        thr <- [0, Enum.at(fail_obs, d, 0)] do
      {:branch, {[{d, @scale}], thr}, {:leaf, other}, {:leaf, t}}
    end
    |> Enum.uniq()
    |> Enum.take(18)
  end

  defp tree_growth_mutations({:branch, feat, yes, no}, fail_obs, depth)
       when depth < @max_tree_depth do
    y_grows =
      for y2 <- tree_growth_mutations(yes, fail_obs, depth + 1) |> Enum.take(8) do
        {:branch, feat, y2, no}
      end

    n_grows =
      for n2 <- tree_growth_mutations(no, fail_obs, depth + 1) |> Enum.take(8) do
        {:branch, feat, yes, n2}
      end

    y_grows ++ n_grows
  end

  defp tree_growth_mutations(_, _, _), do: []

  defp clamp_weight(w) do
    lim = 8 * @scale
    max(-lim, min(lim, w))
  end

  defp normalize_terms(w_map) do
    w_map
    |> Enum.reject(fn {_d, w} -> w == 0 end)
    |> Enum.sort_by(&elem(&1, 0))
  end

  defp eval_terms_approx(terms, obs) do
    Enum.reduce(terms, 0, fn {d, w}, acc ->
      x = Enum.at(obs, d, 0)
      acc + div(w * x, @scale)
    end)
  end

  # --- Simplification / Pruning pass ------------------------------------------

  defp prune_policy(pol, state) do
    {:ok, base_eval} =
      HopperRunner.eval_batch(state.runner, [pol], state.cex_starts, state.target_horizon)

    [base_res] = base_eval.results

    st1 = %{
      state
      | total_steps: state.total_steps + base_eval.steps_executed,
        total_eval_ms: state.total_eval_ms + base_eval.elapsed_ms
    }

    do_prune(pol, base_res, st1, 0)
  end

  defp do_prune(pol, _base_res, state, iter) when iter >= 3, do: {pol, state}

  defp do_prune(pol, base_res, state, iter) do
    simplifications =
      for ax <- 0..2, s <- simplify_axis(get_axis(pol, ax)) do
        put_axis(pol, ax, s)
      end
      |> Enum.uniq()
      |> Enum.reject(&(&1 == pol))
      |> Enum.take(18)

    if simplifications == [] do
      {pol, state}
    else
      {:ok, ev} =
        HopperRunner.eval_batch(
          state.runner,
          simplifications,
          state.cex_starts,
          state.target_horizon
        )

      st2 = %{
        state
        | total_steps: state.total_steps + ev.steps_executed,
          total_eval_ms: state.total_eval_ms + ev.elapsed_ms
      }

      min_ret_floor = div(base_res.min_return_q40 * 99, 100)

      winner =
        Enum.zip(simplifications, ev.results)
        |> Enum.filter(fn {_p, r} ->
          r.min_steps >= base_res.min_steps and r.min_return_q40 >= min_ret_floor
        end)
        |> Enum.min_by(fn {p, r} -> {HopperRunner.policy_size(p), -r.min_return_q40} end, fn ->
          nil
        end)

      case winner do
        nil -> {pol, st2}
        {p2, r2} -> do_prune(p2, r2, st2, iter + 1)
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
    # Fast two-stage screening: screen all candidates on [origin, newest_cex] at
    # adaptive screen_h = min(horizon, max(160, champ_min_steps + 150)), then
    # evaluate the top 6 safe+fast survivors and top 4 highest-speed stepping
    # stones at full horizon on all cex_starts.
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

    # Reserve up to 3 slots for high-return forward-hopping stepping stones
    # so CEGIS can escape standing local optima and stabilize fast gaits.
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

  defp policy_sig({:hopper_policy, pt, pl, pf}) do
    {axis_sig(pt), axis_sig(pl), axis_sig(pf)}
  end

  defp axis_sig({:leaf, t}), do: {:l, t}

  defp axis_sig({:branch, {terms, _thr}, y, n}) do
    dims = Enum.map(terms, fn {d, w} -> {d, if(w < 0, do: -1, else: 1)} end)
    {:b, dims, axis_sig(y), axis_sig(n)}
  end

  defp get_axis({:hopper_policy, pt, _pl, _pf}, 0), do: pt
  defp get_axis({:hopper_policy, _pt, pl, _pf}, 1), do: pl
  defp get_axis({:hopper_policy, _pt, _pl, pf}, 2), do: pf

  defp put_axis({:hopper_policy, _pt, pl, pf}, 0, v), do: {:hopper_policy, v, pl, pf}
  defp put_axis({:hopper_policy, pt, _pl, pf}, 1, v), do: {:hopper_policy, pt, v, pf}
  defp put_axis({:hopper_policy, pt, pl, _pf}, 2, v), do: {:hopper_policy, pt, pl, v}

  # --- Deterministic low-discrepancy starts in MuJoCo [-0.005, 0.005]^12 ------

  @primes [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

  defp build_init_box_starts(count) do
    origin = HopperRunner.init_state_q40()

    corners = [
      offset_state(List.duplicate(@init_radius_q40, 12)),
      offset_state(List.duplicate(-@init_radius_q40, 12)),
      offset_state(
        Enum.map(0..11, fn i ->
          if rem(i, 2) == 0, do: @init_radius_q40, else: -@init_radius_q40
        end)
      ),
      offset_state(
        Enum.map(0..11, fn i ->
          if rem(i, 2) == 0, do: -@init_radius_q40, else: @init_radius_q40
        end)
      )
    ]

    haltons =
      for idx <- 1..max(count, 1) do
        offs =
          Enum.map(@primes, fn base ->
            u = halton(idx, base)
            round((2.0 * u - 1.0) * @init_radius_q40)
          end)

        offset_state(offs)
      end

    ([origin] ++ corners ++ haltons) |> Enum.uniq() |> Enum.take(max(count, 1))
  end

  defp offset_state(offs12) do
    {dq, dv} = Enum.split(offs12, 6)
    q0 = [0, @init_z_u, 0, 0, 0, 0]
    {Enum.zip_with(q0, dq, &+/2), dv}
  end

  defp halton(index, base), do: halton_loop(index, base, 1.0 / base, 0.0)
  defp halton_loop(0, _base, _f, acc), do: acc

  defp halton_loop(i, base, f, acc),
    do: halton_loop(div(i, base), base, f / base, acc + f * rem(i, base))

  # --- Elixir 0-ULP verification + branch witness discovery -------------------

  defp verify_winner_on_elixir(hopper_book_path, pol, steps) do
    mod_name = Module.concat(__MODULE__, "WinXchk#{System.unique_integer([:positive])}")
    {:ok, ex_src} = Muro.emit_file(hopper_book_path, mod_name)
    [{mod, _}] = Code.compile_string(ex_src)

    to_s = fn k -> if k < 0, do: {:sInt, true, -k}, else: {:sInt, false, k} end

    from_s = fn
      {:sInt, false, m} -> m
      {:sInt, true, m} -> -m
    end

    to_t = fn
      -1 -> :tNeg
      0 -> :tZero
      1 -> :tPos
    end

    init_z_s = {:sInt, false, @init_z_u}

    eval_axis = fn
      {:leaf, t}, _s, _rec ->
        to_t.(t)

      {:branch, {terms, thr}, yes, no}, s, rec ->
        {:hopperState, q, v, _} = s

        obs = fn d ->
          case d do
            0 -> mod.subS(elem(q, 2), init_z_s)
            1 -> elem(q, 3)
            2 -> elem(q, 4)
            3 -> elem(q, 5)
            4 -> elem(q, 6)
            5 -> elem(v, 1)
            6 -> elem(v, 2)
            7 -> elem(v, 3)
            8 -> elem(v, 4)
            9 -> elem(v, 5)
            10 -> elem(v, 6)
          end
        end

        acc =
          Enum.reduce(terms, {:sInt, false, 0}, fn {d, w}, a ->
            mod.addS(a, mod.mulS(to_s.(w), obs.(d)))
          end)

        if mod.ltS(acc, to_s.(thr)), do: rec.(yes, s, rec), else: rec.(no, s, rec)
    end

    {:hopper_policy, pt, pl, pf} = pol
    s0 = mod.initHopperState()

    eval_pol = fn st ->
      {:mkAct, eval_axis.(pt, st, eval_axis), eval_axis.(pl, st, eval_axis),
       eval_axis.(pf, st, eval_axis)}
    end

    act0 = eval_pol.(s0)

    # Run rollout and collect visited distinct actions for branch-covering witnesses.
    {cnt, ret, seen_states} =
      Enum.reduce_while(1..max(steps, 1), {s0, 0, 0, %{act0 => s0}}, fn _, {st, r_acc, c, seen} ->
        act = eval_pol.(st)
        {:hopperStepOut, st2, r, h} = mod.stepDiscrete(st, act)
        r2 = r_acc + from_s.(r)
        act2 = eval_pol.(st2)
        seen2 = Map.put_new(seen, act2, st2)
        if h, do: {:cont, {st2, r2, c + 1, seen2}}, else: {:halt, {st2, r2, c, seen2}}
      end)
      |> then(fn {_st, r_acc, c, seen} -> {c, r_acc, seen} end)

    # Also construct clean single-coordinate probe states covering every branch polarity.
    probe_states =
      for d <- 0..10, sgn <- [1, -1] do
        val = sgn * @scale

        q_vals =
          List.replace_at(
            [0, @init_z_u, 0, 0, 0, 0],
            if(d <= 4, do: d + 1, else: 0),
            if(d <= 4, do: if(d == 0, do: @init_z_u + val, else: val), else: 0)
          )

        v_vals =
          if d >= 5,
            do: List.replace_at(List.duplicate(0, 6), d - 5, val),
            else: List.duplicate(0, 6)

        q_tup = List.to_tuple([:vec6 | Enum.map(q_vals, to_s)])
        v_tup = List.to_tuple([:vec6 | Enum.map(v_vals, to_s)])
        {:hopperState, q_tup, v_tup, 0}
      end

    all_witness_map =
      Enum.reduce(probe_states, seen_states, fn st, acc ->
        Map.put_new(acc, eval_pol.(st), st)
      end)

    branch_witnesses =
      all_witness_map
      |> Enum.reject(fn {act, _} -> act == act0 end)
      |> Enum.sort_by(fn {act, _} -> inspect(act) end)
      |> Enum.take(4)
      |> Enum.map(fn {act, {:hopperState, q, v, _}} ->
        q_ints = q |> Tuple.to_list() |> tl() |> Enum.map(from_s)
        v_ints = v |> Tuple.to_list() |> tl() |> Enum.map(from_s)
        {act, q_ints, v_ints}
      end)

    # Interior flexed free-flight state (q3 = -0.05, q4 = -0.05): zero joint-limit
    # or floor contact on step 1, so Muro's kernel reduces stepDiscrete by refl
    # at default fuel in ~6 seconds.
    flex_q =
      {:vec6, {:sInt, false, 0}, init_z_s, {:sInt, false, 0}, {:sInt, true, 54_975_581_389},
       {:sInt, true, 54_975_581_389}, {:sInt, false, 0}}

    flex_s = {:hopperState, flex_q, mod.v6Zero(), 0}
    {:hopperStepOut, _fst2, flex_r, true} = mod.stepDiscrete(flex_s, eval_pol.(flex_s))

    %{
      origin_steps: cnt,
      origin_ret: ret,
      origin_act0: act0,
      flex_step1_ret_q40: from_s.(flex_r),
      branch_witnesses: branch_witnesses
    }
  end

  # --- Muro Policy Book Rendering & Checking ----------------------------------

  @doc """
  Human-readable summary of a synthesized Hopper `PolicyProg`.
  """
  def render_policy_comment({:hopper_policy, pt, pl, pf}) do
    "thigh=(#{render_axis_comment(pt)}), leg=(#{render_axis_comment(pl)}), foot=(#{render_axis_comment(pf)})"
  end

  defp render_axis_comment({:leaf, -1}), do: "tNeg"
  defp render_axis_comment({:leaf, 0}), do: "tZero"
  defp render_axis_comment({:leaf, 1}), do: "tPos"

  defp render_axis_comment({:branch, {terms, thr}, yes, no}) do
    lhs =
      terms
      |> Enum.map_join(" + ", fn {d, w} ->
        "#{format_q40_short(w)}*#{Enum.at(@dim_names, d)}"
      end)

    "if #{lhs} < #{format_q40_short(thr)} then #{render_axis_comment(yes)} else #{render_axis_comment(no)}"
  end

  defp format_q40_short(k) do
    :io_lib.format("~.4f", [k / @scale]) |> IO.iodata_to_binary()
  end

  defp render_policy_book(numeric_path, anchor, pol, stats, regen_cmd) do
    env_import = Path.relative_to(Path.expand(numeric_path), Path.expand(anchor))
    {:hopper_policy, pt, pl, pf} = pol

    regen_line =
      if is_binary(regen_cmd),
        do: "-- Regenerate with:\n--   #{regen_cmd}\n--\n",
        else: ""

    {:mkAct, a0_t, a0_l, a0_f} = stats.origin_act0
    act0_muro = "(mkAct #{a0_t} #{a0_l} #{a0_f})"

    witness_defs =
      stats.branch_witnesses
      |> Enum.with_index(1)
      |> Enum.map_join("\n\n", fn {{{:mkAct, wt, wl, wf}, q6, v6}, idx} ->
        """
        def policyWitnessState#{idx} : run HopperState :=
          hopperState
            #{render_vec6_muro(q6)}
            #{render_vec6_muro(v6)}
            (toU64 0)

        def policy-witness-#{idx}-eq : evidence {policy policyWitnessState#{idx} ≡ (mkAct #{wt} #{wl} #{wf}) : Action} := refl
        """
        |> String.trim_trailing()
      end)

    """
    -- Synthesized state-feedback policy for MuJoCo-faithful Q40 Gymnasium Hopper-v5.
    -- Method: Muro-only two-phase CEGIS with counterexample feedback over generic
    -- CSH-RL Feature Template Language linear half-space decision trees
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1),
    -- executed strictly on Muro-emitted Rust (`rl_hopper.rs`, verified 0 ULP vs Elixir).
    --
    -- Synthesized PolicyProg:
    --   #{render_policy_comment(pol)}
    -- Muro-only CEGIS verification (#{stats.verify_count} starts in [-0.005, 0.005]^12, H=#{stats.target_horizon}):
    --   min_steps=#{stats.min_steps}, mean_steps=#{Float.round(stats.mean_steps, 2)}, min_return=#{Float.round(stats.min_return, 2)}, mean_return=#{Float.round(stats.mean_return, 2)}, mean_dx=#{Float.round(stats.mean_dx, 3)} m
    -- Search throughput: #{stats.total_steps} Muro env steps in #{Float.round(stats.wall_ms / 1000.0, 2)} s (#{stats.steps_per_sec} steps/sec on #{stats.threads} threads, #{stats.considered} candidates, #{stats.cex_count} CEGIS starts).
    -- Honest certification scope: global 11D box-CEGAR invariant and CSH-RL CoindHomo
    -- optimality over all 27 actions on the unsimplified contact-QP dynamics are NOT
    -- proved here (midpoint-preconditioned Rump free-flight bounds break at landing
    -- contact where ||J_1||_inf reaches 6319.51). All stated theorems below are
    -- formally proved at default fuel with zero axioms and zero holes.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.

    import "#{env_import}"

    def synthThighProg : run AxisProg :=
      #{render_axis_muro(pt)}

    def synthLegProg : run AxisProg :=
      #{render_axis_muro(pl)}

    def synthFootProg : run AxisProg :=
      #{render_axis_muro(pf)}

    def synthPolicyProg : run PolicyProg :=
      mkPolicyProg synthThighProg synthLegProg synthFootProg

    -- Deployed policy: literally evaluates the synthesized PolicyProg term.
    def policy : run Π (+s : HopperState) → Action :=
      λ (+s : HopperState) → evalPolicy synthPolicyProg s

    -- Deployed closed-loop Hopper transition under the synthesized policy.
    def closedLoopStep : run Π (+s : HopperState) → HopperStepOut :=
      λ (+s : HopperState) → stepWithProg synthPolicyProg s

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

    def closedLoopSummary : run Π (+s : HopperState) → StepSummary :=
      λ (+s : HopperState) →
        match closedLoopStep s motive (λ _ → StepSummary)
        | hopperStepOut _ rew h => mkStepSummary h rew

    -- -------------------------------------------------------------------------
    -- Checked Formal Evidence (Zero Axioms, Zero Holes, Default Fuel)
    -- -------------------------------------------------------------------------

    def policy-eq-eval : evidence Π (+s : HopperState) →
                                  {policy s ≡ evalPolicy synthPolicyProg s : Action} :=
      λ (+s : HopperState) → refl

    def closedLoop-eq-stepDiscrete : evidence Π (+s : HopperState) →
                                              {closedLoopStep s ≡ stepDiscrete s (policy s) : HopperStepOut} :=
      λ (+s : HopperState) → refl

    def closedLoop-reward-eq : evidence
        Π (+s : HopperState) →
        {stepOutReward (closedLoopStep s)
         ≡ subS (addS (forwardRewardFromX (v6Get (hopperQpos s) 0)
                                          (v6Get (hopperQpos (stepOutState (closedLoopStep s))) 0))
                      (healthyRewardOf (stepOutHealthy (closedLoopStep s))))
                (ctrlCostVec3 (actionToVec3 (policy s))) : SInt} :=
      λ (+s : HopperState) → stepWithProg-reward-eq synthPolicyProg s

    def closedLoop-healthy-eq : evidence
        Π (+s : HopperState) →
        {stepOutHealthy (closedLoopStep s)
         ≡ isHealthyHopper (hopperQpos (stepOutState (closedLoopStep s)))
                           (hopperQvel (stepOutState (closedLoopStep s))) : WBool} :=
      λ (+s : HopperState) → stepWithProg-healthy-eq synthPolicyProg s

    def closedLoop-step-inc : evidence
        Π (+s : HopperState) →
        {hopperStep (stepOutState (closedLoopStep s)) ≡ addi (hopperStep s) (toU64 1) : U64} :=
      λ (+s : HopperState) → stepWithProg-step-inc synthPolicyProg s

    def closedLoopSummary-eq : evidence
        Π (+s : HopperState) →
        {closedLoopSummary s
         ≡ mkStepSummary (stepOutHealthy (closedLoopStep s)) (stepOutReward (closedLoopStep s)) : StepSummary} :=
      λ (+s : HopperState) →
        match closedLoopStep s
          motive (λ out →
            {match out motive (λ _ → StepSummary)
             | hopperStepOut _ rew h => mkStepSummary h rew
             ≡ mkStepSummary (stepOutHealthy out) (stepOutReward out) : StepSummary})
        | hopperStepOut _ _ _ => refl

    -- Direct Muro-kernel-checked evaluation on the real Q40 Hopper dynamics
    -- (checked at default fuel): depends directly on both `policy` and `stepDiscrete`.
    def origin-action-eq : evidence {policy initHopperState ≡ #{act0_muro} : Action} := refl

    #{witness_defs}

    -- Interior flexed healthy state (z = 1.25, q_thigh = -0.05, q_leg = -0.05, strictly
    -- interior to joint stops and above floor so step 1 has zero active QP constraints).
    def interiorFlexState : run HopperState :=
      hopperState
        (vec6 sZero (sInt wfalse (toU64 1374389534720)) sZero
              (sInt wtrue (toU64 54975581389)) (sInt wtrue (toU64 54975581389)) sZero)
        v6Zero
        (toU64 0)

    def interiorFlex-step1-summary-eq : evidence
        {closedLoopSummary interiorFlexState ≡ mkStepSummary wtrue #{render_sint_muro(stats.flex_step1_ret_q40)} : StepSummary} := refl
    """
  end

  defp render_vec6_muro(xs) do
    "(vec6 " <> Enum.map_join(xs, " ", &render_sint_muro/1) <> ")"
  end

  defp render_axis_muro({:leaf, -1}), do: "(aLeaf tNeg)"
  defp render_axis_muro({:leaf, 0}), do: "(aLeaf tZero)"
  defp render_axis_muro({:leaf, 1}), do: "(aLeaf tPos)"

  defp render_axis_muro({:branch, {terms, thr}, yes, no}) do
    "(aBranch (linFeat #{render_terms_muro(terms)} #{render_sint_muro(thr)}) #{render_axis_muro(yes)} #{render_axis_muro(no)})"
  end

  defp render_terms_muro([]), do: "ltnil"

  defp render_terms_muro([{d, w} | rest]) do
    "(ltcons #{d} #{render_sint_muro(w)} #{render_terms_muro(rest)})"
  end

  defp render_sint_muro(0), do: "sZero"
  defp render_sint_muro(k) when k > 0, do: "(sInt wfalse (toU64 #{k}))"
  defp render_sint_muro(k) when k < 0, do: "(sInt wtrue (toU64 #{-k}))"

  defp check_rendered_book(book_text, anchor, checker, fuel) do
    tmp = Path.join(anchor, ".muro_hopper_synth_#{System.unique_integer([:positive])}.muro")
    File.write!(tmp, book_text)

    try do
      case checker.(tmp, fuel) do
        :ok -> :ok
        {:error, msg} -> {:error, msg}
      end
    after
      File.rm(tmp)
    end
  end

  defp format_report_lines(pol, stats, cex_log) do
    [
      "hopper CEGIS (Muro-only Rust runner, 0 ULP vs Elixir): #{render_policy_comment(pol)}",
      "  verify (#{stats.verify_count} starts in [-0.005, 0.005]^12, H=#{stats.target_horizon}): " <>
        "min_steps=#{stats.min_steps}, mean_steps=#{Float.round(stats.mean_steps, 2)}, " <>
        "min_return=#{Float.round(stats.min_return, 2)}, mean_return=#{Float.round(stats.mean_return, 2)}, " <>
        "mean_dx=#{Float.round(stats.mean_dx, 3)} m",
      "  throughput: #{stats.total_steps} Muro env steps in #{Float.round(stats.wall_ms / 1000.0, 2)} s " <>
        "(#{stats.steps_per_sec} steps/sec on #{stats.threads} threads, #{stats.considered} candidates, " <>
        "#{stats.rounds} rounds, #{length(cex_log)} counterexamples added)",
      "  checked Muro policy book: zero axioms, zero holes (default fuel); " <>
        "global 11D contact-QP CoindHomo optimality not proved (honest stop; see book header)"
    ]
  end
end
