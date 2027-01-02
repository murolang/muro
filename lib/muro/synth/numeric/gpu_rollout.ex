defmodule Muro.Synth.Numeric.GpuRollout do
  @moduledoc false

  # Muro-native GPU-batched CEGIS + CEGAR policy synthesis for fixed-width
  # Q40 numeric environments emitted through Muro's WGSL backend
  # (e.g., examples/rl_halfcheetah_gpu.muro).
  #
  # Every candidate rollout executes exclusively Muro's own emitted WGSL
  # compute kernels (`batchRolloutPhaseHCW.wgsl` and
  # `batchRolloutFeedbackHCW.wgsl`) through a persistent Rust wgpu worker
  # built inside the crate emitted by `Muro.emit_wgsl/2`. No outside
  # simulator, Python code, RL library, or hand-written physics appears
  # anywhere in the search loop.
  #
  # Supported GPU rollout schema (validated by `validate_schema/1` before
  # WGSL emission; unsupported schemas are refused with a clear error):
  #   - Wide integers: `I128` and `U128` (4-limb `U32` structs, Q40 scale 2^40).
  #   - Actions: `JointTorqueW` (`twNeg | twZero | twPos`) and single-constructor
  #     `ActionW` (`mkActW` with 6 `JointTorqueW` fields).
  #   - State: single-constructor `HCStateW` `(qpos, qvel, st : U32)` where
  #     `qpos` and `qvel` are single-constructor structs of 9 `I128` coordinates
  #     each (18D HalfCheetah state; `qpos[0]` = x, `qpos[2]` = pitch, `qvel[0]` = vx).
  #   - Policies & rollout inputs: single-constructor `PhasePolicyW`
  #     `(period : U32, j0..j5 : U32)`, `FeedbackRuleW`
  #     `(dim0 : U32, w0 : I64, dim1 : U32, w1 : I64, thr : I128, phaseMask : U32, jointIdx : U32, overrideCode : U32)`,
  #     `FeedbackPolicyW` `(base : PhasePolicyW, r0 : FeedbackRuleW, r1 : FeedbackRuleW)`,
  #     `PhaseRolloutInW` `(s0 : HCStateW, pol : PhasePolicyW, pitchLimit : I128)`, and
  #     `FeedbackRolloutInW` `(s0 : HCStateW, pol : FeedbackPolicyW, pitchLimit : I128)`.
  #   - Rollout output: single-constructor `RolloutOutW` containing four live
  #     fields of types `HCStateW`, `I128`, `U128`, and `U32` (in any order;
  #     exact struct word sizes and summary byte offsets are derived directly
  #     from the book's `data` definitions via `Muro.Emit.Wgsl.Structured` and
  #     cross-checked with compile-time `assert!`s in the generated Rust worker).
  #   - Public `run` definitions: `initHCStateW`, `stepDiscreteCodeW`,
  #     `batchRolloutPhaseHCW : Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec PhaseRolloutInW n) → Vec RolloutOutW n`,
  #     and `batchRolloutFeedbackHCW : Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec FeedbackRolloutInW n) → Vec RolloutOutW n`.

  @scale 1_099_511_627_776
  @pitch_limit_q40 1_099_511_627_776
  @periods [2, 4, 6, 8]
  @max_batch_lanes 8192
  @supported_qpos 9
  @supported_qvel 9
  @supported_joints 6

  @required_data ~w(
    I128 U128 JointTorqueW ActionW
    HCStateW PhasePolicyW FeedbackRuleW FeedbackPolicyW
    PhaseRolloutInW FeedbackRolloutInW RolloutOutW
  )

  @required_runs ~w(
    initHCStateW stepDiscreteCodeW
    batchRolloutPhaseHCW batchRolloutFeedbackHCW
  )

  @required_defs @required_data ++ @required_runs

  @default_hc_schema %{
    num_qpos: 9,
    num_qvel: 9,
    state_dims: 18,
    num_joints: 6,
    state_words: 73,
    phase_in_words: 84,
    feedback_in_words: 110,
    rollout_out_words: 82,
    final_x_byte_off: 0,
    final_st_byte_off: 288,
    ret_byte_off: 292,
    max_pitch_byte_off: 308,
    first_fail_byte_off: 324
  }

  @doc false
  def gpu_rollout_book?(book) when is_list(book) do
    names = MapSet.new(book, &Map.get(&1, :name))

    Enum.all?(@required_defs, &MapSet.member?(names, &1)) or
      ((MapSet.member?(names, "batchRolloutPhaseHCW") or
          MapSet.member?(names, "batchRolloutFeedbackHCW")) and
         not MapSet.member?(names, "step"))
  end

  @doc false
  def validate_schema(book) when is_list(book) do
    data_map = for %{kind: :data, name: name} = d <- book, into: %{}, do: {name, d}
    run_map = for %{mode: :run, name: name} = d <- book, into: %{}, do: {name, d}
    ty_ctx = %{data: data_map}

    with :ok <- check_required_data(data_map),
         :ok <- check_required_runs(run_map),
         {:ok, i128_ty} <- check_wide_128("I128", ty_ctx),
         {:ok, u128_ty} <- check_wide_128("U128", ty_ctx),
         {:ok, torque_ty} <- check_joint_torque(ty_ctx),
         {:ok, hc_state_ty, state_info} <- extract_hc_state(ty_ctx, i128_ty),
         {:ok, phase_pol_ty, num_joints} <- extract_phase_policy(ty_ctx),
         :ok <- check_action_type(ty_ctx, torque_ty, num_joints),
         {:ok, fb_rule_ty} <- check_feedback_rule(ty_ctx, i128_ty),
         {:ok, fb_pol_ty} <- check_feedback_policy(ty_ctx, phase_pol_ty, fb_rule_ty),
         {:ok, phase_in_words} <-
           check_rollout_in("PhaseRolloutInW", ty_ctx, hc_state_ty, phase_pol_ty, i128_ty),
         {:ok, feedback_in_words} <-
           check_rollout_in("FeedbackRolloutInW", ty_ctx, hc_state_ty, fb_pol_ty, i128_ty),
         {:ok, out_layout} <-
           extract_rollout_out(ty_ctx, hc_state_ty, i128_ty, u128_ty, state_info),
         :ok <-
           check_rollout_kernel(run_map, "batchRolloutPhaseHCW", "PhaseRolloutInW"),
         :ok <-
           check_rollout_kernel(run_map, "batchRolloutFeedbackHCW", "FeedbackRolloutInW") do
      {:ok,
       Map.merge(state_info, %{
         num_joints: num_joints,
         phase_in_words: phase_in_words,
         feedback_in_words: feedback_in_words,
         rollout_out_words: out_layout.rollout_out_words,
         final_x_byte_off: out_layout.final_x_byte_off,
         final_st_byte_off: out_layout.final_st_byte_off,
         ret_byte_off: out_layout.ret_byte_off,
         max_pitch_byte_off: out_layout.max_pitch_byte_off,
         first_fail_byte_off: out_layout.first_fail_byte_off
       })}
    end
  end

  defp schema_err(detail) do
    {:error,
     "unsupported GPU rollout schema: #{detail} " <>
       "(supported schema: 6-joint, 18D Q40 HalfCheetah GPU rollout with HCStateW, " <>
       "PhasePolicyW, FeedbackRuleW, FeedbackPolicyW, PhaseRolloutInW, FeedbackRolloutInW, " <>
       "RolloutOutW, ActionW, JointTorqueW, I128, U128, initHCStateW, stepDiscreteCodeW, " <>
       "batchRolloutPhaseHCW, and batchRolloutFeedbackHCW)"}
  end

  defp check_required_data(data_map) do
    missing = Enum.reject(@required_data, &Map.has_key?(data_map, &1))

    if missing == [] do
      :ok
    else
      schema_err("missing required data definition(s): #{Enum.join(missing, ", ")}")
    end
  end

  defp check_required_runs(run_map) do
    Enum.reduce_while(@required_runs, :ok, fn name, :ok ->
      case Map.fetch(run_map, name) do
        {:ok, defn} ->
          if Map.get(defn, :export, true),
            do: {:cont, :ok},
            else: {:halt, schema_err("#{name} must be a public run")}

        :error ->
          {:halt, schema_err("missing required public run #{name}")}
      end
    end)
  end

  defp resolve_data_ty(name, ty_ctx) do
    case Muro.Emit.Wgsl.Structured.resolve_ty({:var, name}, ty_ctx) do
      {:ok, ty} -> {:ok, ty}
      {:error, reason} -> schema_err("#{name} cannot be lowered to WGSL: #{reason}")
    end
  end

  defp check_wide_128(name, ty_ctx) do
    with {:ok, ty} <- resolve_data_ty(name, ty_ctx) do
      case ty do
        {:struct, ^name, _, [{_, :u32}, {_, :u32}, {_, :u32}, {_, :u32}]} ->
          {:ok, ty}

        _ ->
          schema_err("#{name} must be a single-constructor struct of four U32 limbs")
      end
    end
  end

  defp check_joint_torque(ty_ctx) do
    with {:ok, ty} <- resolve_data_ty("JointTorqueW", ty_ctx) do
      case ty do
        {:enum, "JointTorqueW", ["twNeg", "twZero", "twPos"]} ->
          {:ok, ty}

        _ ->
          schema_err("JointTorqueW must be a nullary enum with constructors twNeg, twZero, twPos")
      end
    end
  end

  defp extract_hc_state(ty_ctx, i128_ty) do
    with {:ok, ty} <- resolve_data_ty("HCStateW", ty_ctx) do
      case ty do
        {:struct, "HCStateW", _, [{_, qpos_ty}, {_, qvel_ty}, {_, :u32}]} ->
          with {:ok, num_qpos} <- count_i128_vec_fields("HCStateW.qpos", qpos_ty, i128_ty),
               {:ok, num_qvel} <- count_i128_vec_fields("HCStateW.qvel", qvel_ty, i128_ty) do
            state_dims = num_qpos + num_qvel

            if num_qpos == @supported_qpos and num_qvel == @supported_qvel do
              qpos_words = Muro.Emit.Wgsl.Structured.type_words(qpos_ty)
              qvel_words = Muro.Emit.Wgsl.Structured.type_words(qvel_ty)
              state_words = Muro.Emit.Wgsl.Structured.type_words(ty)

              {:ok, ty,
               %{
                 num_qpos: num_qpos,
                 num_qvel: num_qvel,
                 state_dims: state_dims,
                 state_words: state_words,
                 final_x_word_in_state: 0,
                 final_st_word_in_state: qpos_words + qvel_words
               }}
            else
              schema_err(
                "HCStateW has #{state_dims}D state (#{num_qpos} qpos + #{num_qvel} qvel I128 fields); " <>
                  "expected #{@supported_qpos + @supported_qvel}D (#{@supported_qpos} qpos + #{@supported_qvel} qvel)"
              )
            end
          end

        _ ->
          schema_err("HCStateW must be a single-constructor struct of (qpos, qvel, st : U32)")
      end
    end
  end

  defp count_i128_vec_fields(label, {:struct, _, _, fields}, i128_ty) when fields != [] do
    if Enum.all?(fields, fn {_, fty} -> fty == i128_ty end) do
      {:ok, length(fields)}
    else
      schema_err("#{label} must be a single-constructor struct of I128 fields")
    end
  end

  defp count_i128_vec_fields(label, _other, _i128_ty) do
    schema_err("#{label} must be a single-constructor struct of I128 fields")
  end

  defp extract_phase_policy(ty_ctx) do
    with {:ok, ty} <- resolve_data_ty("PhasePolicyW", ty_ctx) do
      case ty do
        {:struct, "PhasePolicyW", _, [{_, :u32} | joint_fields]}
        when joint_fields != [] ->
          if Enum.all?(joint_fields, fn {_, fty} -> fty == :u32 end) do
            num_joints = length(joint_fields)

            if num_joints == @supported_joints do
              {:ok, ty, num_joints}
            else
              schema_err(
                "PhasePolicyW has #{num_joints} joint field(s); expected #{@supported_joints}"
              )
            end
          else
            schema_err("PhasePolicyW fields must all have type U32")
          end

        _ ->
          schema_err(
            "PhasePolicyW must be a single-constructor struct of (period : U32, j0..j5 : U32)"
          )
      end
    end
  end

  defp check_action_type(ty_ctx, torque_ty, num_joints) do
    with {:ok, ty} <- resolve_data_ty("ActionW", ty_ctx) do
      case ty do
        {:struct, "ActionW", "mkActW", fields} ->
          cond do
            not Enum.all?(fields, fn {_, fty} -> fty == torque_ty end) ->
              schema_err("ActionW fields must all have type JointTorqueW")

            length(fields) != num_joints ->
              schema_err(
                "ActionW has #{length(fields)} joint field(s), which does not match PhasePolicyW (#{num_joints})"
              )

            true ->
              :ok
          end

        _ ->
          schema_err(
            "ActionW must be a single-constructor struct mkActW with #{num_joints} JointTorqueW fields"
          )
      end
    end
  end

  defp check_feedback_rule(ty_ctx, i128_ty) do
    with {:ok, ty} <- resolve_data_ty("FeedbackRuleW", ty_ctx) do
      expected = [:u32, :i64, :u32, :i64, i128_ty, :u32, :u32, :u32]

      case ty do
        {:struct, "FeedbackRuleW", _, fields} ->
          if Enum.map(fields, &elem(&1, 1)) == expected do
            {:ok, ty}
          else
            schema_err(
              "FeedbackRuleW fields must have types (U32, I64, U32, I64, I128, U32, U32, U32)"
            )
          end

        _ ->
          schema_err("FeedbackRuleW must be a single-constructor struct")
      end
    end
  end

  defp check_feedback_policy(ty_ctx, phase_pol_ty, fb_rule_ty) do
    with {:ok, ty} <- resolve_data_ty("FeedbackPolicyW", ty_ctx) do
      case ty do
        {:struct, "FeedbackPolicyW", _, [{_, ^phase_pol_ty}, {_, ^fb_rule_ty}, {_, ^fb_rule_ty}]} ->
          {:ok, ty}

        _ ->
          schema_err(
            "FeedbackPolicyW must be a single-constructor struct of (PhasePolicyW, FeedbackRuleW, FeedbackRuleW)"
          )
      end
    end
  end

  defp check_rollout_in(name, ty_ctx, hc_state_ty, pol_ty, i128_ty) do
    with {:ok, ty} <- resolve_data_ty(name, ty_ctx) do
      case ty do
        {:struct, ^name, _, [{_, ^hc_state_ty}, {_, ^pol_ty}, {_, ^i128_ty}]} ->
          {:ok, Muro.Emit.Wgsl.Structured.type_words(ty)}

        _ ->
          schema_err("#{name} must be a single-constructor struct of (HCStateW, policy, I128)")
      end
    end
  end

  defp extract_rollout_out(ty_ctx, hc_state_ty, i128_ty, u128_ty, state_info) do
    with {:ok, ty} <- resolve_data_ty("RolloutOutW", ty_ctx) do
      case ty do
        {:struct, "RolloutOutW", _, fields} ->
          {offsets, total_words} =
            Enum.reduce(fields, {%{}, 0}, fn {_fname, fty}, {acc, word_off} ->
              key =
                cond do
                  fty == hc_state_ty -> :final_state
                  fty == i128_ty -> :ret
                  fty == u128_ty -> :max_pitch
                  fty == :u32 -> :first_fail
                  true -> :other
                end

              acc2 = Map.update(acc, key, [word_off], &[word_off | &1])
              {acc2, word_off + Muro.Emit.Wgsl.Structured.type_words(fty)}
            end)

          case offsets do
            %{
              final_state: [fs_w],
              ret: [ret_w],
              max_pitch: [mp_w],
              first_fail: [ff_w]
            }
            when map_size(offsets) == 4 ->
              {:ok,
               %{
                 rollout_out_words: total_words,
                 final_x_byte_off: (fs_w + state_info.final_x_word_in_state) * 4,
                 final_st_byte_off: (fs_w + state_info.final_st_word_in_state) * 4,
                 ret_byte_off: ret_w * 4,
                 max_pitch_byte_off: mp_w * 4,
                 first_fail_byte_off: ff_w * 4
               }}

            _ ->
              schema_err(
                "RolloutOutW must be a single-constructor struct with exactly four live fields of types HCStateW, I128, U128, and U32"
              )
          end

        _ ->
          schema_err("RolloutOutW must be a single-constructor struct")
      end
    end
  end

  defp check_rollout_kernel(run_map, name, in_type) do
    defn = Map.fetch!(run_map, name)
    {live_doms, ret_ty} = peel_live_pi(defn.type)

    case {live_doms, ret_ty} do
      {[:nat, {:app, {:app, {:var, "Vec"}, {:var, ^in_type}}, _}],
       {:app, {:app, {:var, "Vec"}, {:var, "RolloutOutW"}}, _}} ->
        :ok

      _ ->
        schema_err(
          "#{name} must have type Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec #{in_type} n) → Vec RolloutOutW n"
        )
    end
  end

  defp peel_live_pi(ty, acc \\ [])

  defp peel_live_pi({:pi, qty, dom, _name, cod}, acc) do
    if Muro.Grade.kernel_qty(qty) == :erased do
      peel_live_pi(cod, acc)
    else
      peel_live_pi(cod, [dom | acc])
    end
  end

  defp peel_live_pi(ret, acc), do: {Enum.reverse(acc), ret}

  defp load_book_for_schema(path, opts, fuel) do
    case Keyword.fetch(opts, :book) do
      {:ok, book} when is_list(book) -> {:ok, book}
      _ -> Muro.Load.file(path, fuel: fuel)
    end
  end

  @doc false
  def run(path, opts \\ []) when is_binary(path) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Muro.Check.default_fuel())
    anchor = Keyword.get(opts, :anchor, Path.dirname(Path.expand(path)))
    regen_cmd = Keyword.get(opts, :regen_cmd)
    checker = Keyword.get(opts, :checker, fn file, f -> Muro.check_file(file, fuel: f) end)
    worker_starter = Keyword.get(opts, :worker_starter, &start_worker/4)
    periods = Keyword.get(opts, :periods, @periods)
    stage1_budget = Keyword.get(opts, :stage1_budget, %{2 => 512, 4 => 1024, 6 => 768, 8 => 768})
    stage1_horizon = Keyword.get(opts, :stage1_horizon, 60)
    cegis_horizon = Keyword.get(opts, :cegis_horizon, 100)
    verify_mid_horizon = Keyword.get(opts, :verify_mid_horizon, 500)
    verify_full_horizon = Keyword.get(opts, :verify_full_horizon, 1000)
    max_cegar_rounds = Keyword.get(opts, :max_cegar_rounds, 3)
    max_coord_sweeps = Keyword.get(opts, :max_coord_sweeps, 5)
    run_feedback = Keyword.get(opts, :run_feedback, true)
    quiet = Keyword.get(opts, :quiet, false)

    with {:ok, book} <-
           (case load_book_for_schema(path, opts, fuel) do
              {:ok, b} -> {:ok, b}
              {:error, msg} -> {:error, :book, msg}
            end),
         {:ok, schema} <-
           (case validate_schema(book) do
              {:ok, s} -> {:ok, s}
              {:error, msg} -> {:error, :usage, msg}
            end) do
      t0 = System.monotonic_time(:millisecond)

      work_dir =
        Path.join(System.tmp_dir!(), "muro_hc_gpu_synth_#{System.unique_integer([:positive])}")

      File.rm_rf!(work_dir)
      File.mkdir_p!(work_dir)

      try do
        log(quiet, "muro.synth (gpu-rollout): emitting WGSL crate from #{path}...")

        case Muro.emit_wgsl(path, out: work_dir, fuel: fuel) do
          {:error, reason} ->
            {:error, :usage, "WGSL emission failed: #{inspect(reason)}"}

          {:ok, _files} ->
            crate_name = path |> Path.basename(".muro") |> Muro.Emit.WgslHost.package_name()

            case worker_starter.(work_dir, crate_name, schema, quiet) do
              {:error, msg} ->
                {:error, :usage, msg}

              {:ok, worker} ->
                try do
                  search_result =
                    run_search(worker, work_dir, schema, %{
                      periods: periods,
                      stage1_budget: stage1_budget,
                      stage1_horizon: stage1_horizon,
                      cegis_horizon: cegis_horizon,
                      verify_mid_horizon: verify_mid_horizon,
                      verify_full_horizon: verify_full_horizon,
                      max_cegar_rounds: max_cegar_rounds,
                      max_coord_sweeps: max_coord_sweeps,
                      run_feedback: run_feedback,
                      quiet: quiet,
                      t0: t0
                    })

                  finalize_result(path, anchor, regen_cmd, checker, fuel, search_result)
                after
                  stop_worker(worker)
                end
            end
        end
      after
        File.rm_rf!(work_dir)
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Generic Unseeded CEGIS + CEGAR Search on GPU
  # ---------------------------------------------------------------------------

  defp run_search(worker, work_dir, schema, cfg) do
    # Deterministic reset + 19 perturbed starts from [-0.1, 0.1]^(num_qpos + num_qvel)
    verify_starts = build_reset_starts(20, schema)
    # Initial CEGAR working set: nominal reset + 3 perturbed starts
    cex_indices = [0, 1, 2, 3]

    stats = %{
      candidates_evaluated: 0,
      env_steps: 0,
      gpu_ms: 0.0,
      dispatches: 0,
      cegar_rounds: 0
    }

    waveforms_by_p = Map.new(cfg.periods, fn p -> {p, canonical_waveforms(p)} end)

    # -------------------------------------------------------------------------
    # Stage 1: Broad unseeded exploration across P in {2, 4, 6, 8}
    # -------------------------------------------------------------------------
    log(
      cfg.quiet,
      "Stage 1: broad unseeded phase-clock sweep across P=#{inspect(cfg.periods)} (H=#{cfg.stage1_horizon})..."
    )

    stage1_starts = [Enum.at(verify_starts, 0), Enum.at(verify_starts, 1)]

    {stage1_elites, stats, _rng} =
      Enum.reduce(cfg.periods, {%{}, stats, 20_260_417}, fn p, {elites_acc, st, rng} ->
        waves = Map.fetch!(waveforms_by_p, p)
        n_cands = Map.get(cfg.stage1_budget, p, 2048)
        {cands, rng2} = sample_phase_candidates(p, waves, n_cands, rng)

        {scored, st2} =
          eval_phase_batch(worker, work_dir, cands, stage1_starts, cfg.stage1_horizon, st)

        top = select_diverse_elites(scored, 12, 2)
        best = hd(top)

        log(
          cfg.quiet,
          "  Stage 1 P=#{p}: #{length(cands)} cands -> best upright=#{best.upright_count}/#{length(stage1_starts)} " <>
            "mean_ret=#{fmt_q40(best.mean_ret)} min_ret=#{fmt_q40(best.min_ret)} max_pitch=#{fmt_q40(best.max_pitch)}"
        )

        {Map.put(elites_acc, p, top), st2, rng2}
      end)

    # -------------------------------------------------------------------------
    # Stage 2: GPU-batched CEGIS coordinate refinement + CEGAR feedback loop
    # -------------------------------------------------------------------------
    {final_elites, best_phase_verified, cex_log, final_cex_indices, stats} =
      cegar_loop(
        worker,
        work_dir,
        cfg,
        waveforms_by_p,
        verify_starts,
        cex_indices,
        stage1_elites,
        [],
        stats,
        0
      )

    # -------------------------------------------------------------------------
    # Stage 3: Small phase-indexed state-feedback family on top of winning phase policy
    # -------------------------------------------------------------------------
    {best_overall, feedback_summary, stats} =
      if cfg.run_feedback and best_phase_verified != nil do
        run_feedback_stage(
          worker,
          work_dir,
          cfg,
          best_phase_verified,
          verify_starts,
          final_cex_indices,
          stats
        )
      else
        {best_phase_verified, nil, stats}
      end

    elapsed_ms = System.monotonic_time(:millisecond) - cfg.t0
    steps_per_sec = if elapsed_ms > 0, do: stats.env_steps / (elapsed_ms / 1000.0), else: 0.0

    gpu_steps_per_sec =
      if stats.gpu_ms > 0, do: stats.env_steps / (stats.gpu_ms / 1000.0), else: 0.0

    log(
      cfg.quiet,
      "Search done in #{Float.round(elapsed_ms / 1000.0, 2)}s: " <>
        "#{stats.candidates_evaluated} candidates, #{stats.env_steps} GPU env steps " <>
        "(#{round(steps_per_sec)} wall steps/s, #{round(gpu_steps_per_sec)} GPU kernel steps/s)."
    )

    %{
      best: best_overall,
      best_phase: best_phase_verified,
      feedback_summary: feedback_summary,
      elites_by_p: final_elites,
      cex_log: Enum.reverse(cex_log),
      cex_indices: final_cex_indices,
      verify_starts_count: length(verify_starts),
      verify_full_horizon: cfg.verify_full_horizon,
      stats:
        Map.merge(stats, %{
          elapsed_ms: elapsed_ms,
          wall_steps_per_sec: steps_per_sec,
          gpu_steps_per_sec: gpu_steps_per_sec
        })
    }
  end

  defp cegar_loop(
         worker,
         work_dir,
         cfg,
         waveforms_by_p,
         verify_starts,
         cex_indices,
         elites_by_p,
         cex_log,
         stats,
         round
       ) do
    cex_starts = Enum.map(cex_indices, &Enum.at(verify_starts, &1))
    # Progressive horizon across CEGAR rounds: 100 -> 200 -> 250 (bounded by verify_full_horizon)
    round_horizon =
      case round do
        0 -> cfg.cegis_horizon
        1 -> min(cfg.cegis_horizon * 2, cfg.verify_full_horizon)
        _ -> min(div(cfg.cegis_horizon * 5, 2), cfg.verify_full_horizon)
      end

    log(
      cfg.quiet,
      "Stage 2 CEGAR round #{round}: refining across #{length(cex_starts)} counterexample starts (H=#{round_horizon})..."
    )

    # Re-score current elites on the current cex_starts at round_horizon
    {elites_by_p, stats} =
      Enum.reduce(cfg.periods, {%{}, stats}, fn p, {acc, st} ->
        cands = elites_by_p |> Map.get(p, []) |> Enum.map(& &1.cand) |> Enum.uniq()
        {scored, st2} = eval_phase_batch(worker, work_dir, cands, cex_starts, round_horizon, st)
        {Map.put(acc, p, select_diverse_elites(scored, 8, 2)), st2}
      end)

    # Choose active periods: all 4 periods in round 0; top 2 periods in round 1; winning period in round 2+
    active_periods =
      cond do
        round == 0 ->
          cfg.periods

        round == 1 ->
          cfg.periods
          |> Enum.sort_by(
            fn p ->
              case Map.get(elites_by_p, p, []) do
                [best | _] -> rank_key(best)
                [] -> {0, 0, 0, -1_000_000_000_000_000}
              end
            end,
            :desc
          )
          |> Enum.take(2)

        true ->
          cfg.periods
          |> Enum.sort_by(
            fn p ->
              case Map.get(elites_by_p, p, []) do
                [best | _] -> rank_key(best)
                [] -> {0, 0, 0, -1_000_000_000_000_000}
              end
            end,
            :desc
          )
          |> Enum.take(1)
      end

    # CEGIS 1-joint coordinate sweeps per active period
    {elites_by_p, stats} =
      Enum.reduce(active_periods, {elites_by_p, stats}, fn p, {e_acc, st} ->
        waves = Map.fetch!(waveforms_by_p, p)
        elites0 = Map.get(e_acc, p, [])

        {elites1, st1} =
          cegis_coord_refine(
            worker,
            work_dir,
            p,
            waves,
            elites0,
            cex_starts,
            round_horizon,
            cfg.max_coord_sweeps,
            st,
            cfg.quiet
          )

        # Coupled 2-joint sweep around top elite of active period in rounds 0..1
        {elites2, st2} =
          if elites1 != [] and round <= 1 and p in [4, 6, 8] do
            cegis_pair_refine(
              worker,
              work_dir,
              p,
              waves,
              elites1,
              cex_starts,
              round_horizon,
              st1,
              cfg.quiet
            )
          else
            {elites1, st1}
          end

        {Map.put(e_acc, p, elites2), st2}
      end)

    # CEGAR verification on ALL 20 perturbed starts at H = verify_mid_horizon -> verify_full_horizon
    pool =
      cfg.periods
      |> Enum.flat_map(fn p ->
        elites_by_p |> Map.get(p, []) |> Enum.take(4) |> Enum.map(& &1.cand)
      end)
      |> Enum.uniq()

    {mid_scored, stats} =
      eval_phase_batch(worker, work_dir, pool, verify_starts, cfg.verify_mid_horizon, stats)

    top_for_full =
      mid_scored
      |> Enum.sort_by(&rank_key/1, :desc)
      |> Enum.take(6)
      |> Enum.map(& &1.cand)

    {full_scored, stats} =
      eval_phase_batch(
        worker,
        work_dir,
        top_for_full,
        verify_starts,
        cfg.verify_full_horizon,
        stats
      )

    ranked_full = Enum.sort_by(full_scored, &rank_key/1, :desc)
    best_full = hd(ranked_full)
    stats = %{stats | cegar_rounds: stats.cegar_rounds + 1}

    log(
      cfg.quiet,
      "  CEGAR round #{round} verify (20 starts x H=#{cfg.verify_full_horizon}): " <>
        "best P=#{best_full.cand.period} upright=#{best_full.upright_count}/#{length(verify_starts)} " <>
        "mean_ret=#{fmt_q40(best_full.mean_ret)} min_ret=#{fmt_q40(best_full.min_ret)} " <>
        "max_pitch=#{fmt_q40(best_full.max_pitch)} mean_vx=#{fmt_vx(best_full.mean_final_x, cfg.verify_full_horizon)}"
    )

    # Find failing or worst counterexample start(s) not yet in cex_indices
    failing_starts =
      best_full.per_start
      |> Enum.with_index()
      |> Enum.filter(fn {r, idx} -> r.first_fail > 0 and idx not in cex_indices end)
      |> Enum.sort_by(fn {r, _idx} -> {r.first_fail, r.ret} end)

    worst_low_ret =
      best_full.per_start
      |> Enum.with_index()
      |> Enum.reject(fn {_r, idx} -> idx in cex_indices end)
      |> Enum.sort_by(fn {r, _idx} -> r.ret end)

    new_cex =
      cond do
        failing_starts != [] ->
          Enum.take(failing_starts, 2)

        round == 0 and length(cex_indices) < 6 and worst_low_ret != [] ->
          # Add the single hardest (lowest-return) start for robustness even if all upright
          Enum.take(worst_low_ret, 2)

        true ->
          []
      end

    if new_cex == [] or round + 1 >= cfg.max_cegar_rounds do
      {elites_by_p, best_full, cex_log, cex_indices, stats}
    else
      added_indices = Enum.map(new_cex, &elem(&1, 1))

      new_entries =
        Enum.map(new_cex, fn {r, idx} ->
          %{
            round: round,
            start_idx: idx,
            first_fail: r.first_fail,
            max_pitch_q40: r.max_pitch,
            return_q40: r.ret,
            reason:
              if(r.first_fail > 0,
                do: "pitch bound exceeded at step #{r.first_fail}",
                else: "lowest-return start (#{fmt_q40(r.ret)}) added for robustness refinement"
              )
          }
        end)

      log(
        cfg.quiet,
        "  CEGAR counterexamples fed back: starts #{inspect(added_indices, charlists: :as_lists)}"
      )

      cegar_loop(
        worker,
        work_dir,
        cfg,
        waveforms_by_p,
        verify_starts,
        cex_indices ++ added_indices,
        elites_by_p,
        Enum.reverse(new_entries) ++ cex_log,
        stats,
        round + 1
      )
    end
  end

  defp cegis_coord_refine(
         worker,
         work_dir,
         p,
         waves,
         elites,
         cex_starts,
         horizon,
         max_sweeps,
         stats,
         quiet
       ) do
    seen0 = MapSet.new(elites, & &1.cand)

    {final_elites, final_stats, _seen} =
      Enum.reduce_while(1..max_sweeps, {elites, stats, seen0}, fn sweep, {cur_elites, st, seen} ->
        max_parents =
          cond do
            p <= 4 -> if sweep <= 2, do: 4, else: 3
            p == 6 -> if sweep == 1, do: 3, else: 2
            true -> if sweep == 1, do: 2, else: 1
          end

        parents = Enum.take(cur_elites, max_parents)

        neighbors =
          for parent <- parents,
              j <- 0..5,
              w <- waves,
              cand = put_joint_wave(parent.cand, j, w),
              not MapSet.member?(seen, cand) do
            cand
          end
          |> Enum.uniq()

        if neighbors == [] do
          {:halt, {cur_elites, st, seen}}
        else
          {scored, st2} = eval_phase_batch(worker, work_dir, neighbors, cex_starts, horizon, st)
          seen2 = Enum.reduce(neighbors, seen, &MapSet.put(&2, &1))
          merged = select_diverse_elites(cur_elites ++ scored, 8, 2)
          prev_best = hd(cur_elites)
          new_best = hd(merged)

          log(
            quiet,
            "  CEGIS P=#{p} sweep #{sweep}: +#{length(neighbors)} 1-joint neighbors -> " <>
              "best upright=#{new_best.upright_count}/#{length(cex_starts)} " <>
              "mean_ret=#{fmt_q40(new_best.mean_ret)} min_ret=#{fmt_q40(new_best.min_ret)}"
          )

          if rank_key(new_best) > rank_key(prev_best) do
            {:cont, {merged, st2, seen2}}
          else
            {:halt, {merged, st2, seen2}}
          end
        end
      end)

    {final_elites, final_stats}
  end

  defp cegis_pair_refine(worker, work_dir, p, waves, elites, cex_starts, horizon, stats, quiet) do
    top = hd(elites)
    # Compact diverse waveform set (<= 24 waveforms) so each 2-joint pair is <= 576 candidates
    cur_ws = Tuple.to_list(top.cand.joints)

    sub_waves =
      if length(waves) <= 24 do
        waves
      else
        half = div(p, 2)
        w1 = max(1, div(p, 4))
        w3 = p - w1

        preferred =
          Enum.filter(waves, fn w ->
            w.wid in [0, w1, half, w3] and
              ((w.lo == -1 and w.hi == 1) or (w.lo == 0 and w.hi == 1) or
                 (w.lo == -1 and w.hi == 0))
          end)

        (cur_ws ++ preferred ++ waves) |> Enum.uniq() |> Enum.take(24)
      end

    joint_pairs = [{0, 1}, {1, 2}, {3, 4}, {4, 5}, {0, 3}, {1, 4}]

    Enum.reduce(joint_pairs, {elites, stats}, fn {j1, j2}, {cur_elites, st} ->
      parent = hd(cur_elites)

      neighbors =
        for w1 <- sub_waves,
            w2 <- sub_waves,
            cand = parent.cand |> put_joint_wave(j1, w1) |> put_joint_wave(j2, w2),
            cand != parent.cand do
          cand
        end
        |> Enum.uniq()

      {scored, st2} = eval_phase_batch(worker, work_dir, neighbors, cex_starts, horizon, st)
      merged = select_diverse_elites(cur_elites ++ scored, 8, 2)
      new_best = hd(merged)

      if rank_key(new_best) > rank_key(parent) do
        log(
          quiet,
          "  CEGIS P=#{p} 2-joint (#{j1},#{j2}): +#{length(neighbors)} cands -> " <>
            "IMPROVED mean_ret=#{fmt_q40(new_best.mean_ret)} min_ret=#{fmt_q40(new_best.min_ret)}"
        )
      end

      {merged, st2}
    end)
  end

  # ---------------------------------------------------------------------------
  # Stage 3: Small Phase-Indexed State-Feedback Family (FeedbackPolicyW)
  # ---------------------------------------------------------------------------

  defp run_feedback_stage(worker, work_dir, cfg, best_phase, verify_starts, cex_indices, stats) do
    cex_starts = Enum.map(cex_indices, &Enum.at(verify_starts, &1))
    base = best_phase.cand
    p = base.period
    all_mask = Bitwise.bsl(1, p) - 1

    noop = %{
      dim0: 2,
      w0: 0,
      dim1: 0,
      w1: 0,
      thr: 0,
      phase_mask: 0,
      joint_idx: 6,
      override_code: 1
    }

    # Generic single-dimension state-feedback override templates:
    # dims: 1 (rootz), 2 (pitch), 9 (vx), 11 (pitch_vel), 3..8 (joint angles)
    dims_thrs = [
      {2,
       [
         round(-0.35 * @scale),
         round(-0.15 * @scale),
         0,
         round(0.15 * @scale),
         round(0.35 * @scale)
       ]},
      {11, [round(-2.0 * @scale), 0, round(2.0 * @scale)]},
      {1, [round(-0.15 * @scale), 0, round(0.15 * @scale)]},
      {9, [round(3.0 * @scale), round(6.0 * @scale)]},
      {3, [0]},
      {6, [0]}
    ]

    # Phase masks: all phases + individual phase bits
    masks = [all_mask | Enum.map(0..(p - 1), &Bitwise.bsl(1, &1))]

    rules_1 =
      for {dim, thrs} <- dims_thrs,
          w0 <- [-1, 1],
          thr <- thrs,
          mask <- masks,
          j <- 0..5,
          oc <- [0, 1, 2] do
        %{
          dim0: dim,
          w0: w0,
          dim1: 0,
          w1: 0,
          thr: if(w0 == -1, do: -thr, else: thr),
          phase_mask: mask,
          joint_idx: j,
          override_code: oc
        }
      end

    # Deterministic subsample to at most 800 1-rule candidates to keep GPU wall time modest
    rules_1 =
      if length(rules_1) > 800 do
        step = div(length(rules_1), 800)
        rules_1 |> Enum.take_every(max(step, 1)) |> Enum.take(800)
      else
        rules_1
      end

    fb_horizon = min(cfg.cegis_horizon * 2, cfg.verify_full_horizon)
    fb_cands_1 = Enum.map(rules_1, fn r -> %{base: base, r0: r, r1: noop} end)
    base_fb = %{base: base, r0: noop, r1: noop}

    log(
      cfg.quiet,
      "Stage 3: GPU phase-indexed state-feedback sweep (#{length(fb_cands_1)} 1-rule candidates, H=#{fb_horizon})..."
    )

    {[base_res | scored_1], stats} =
      eval_feedback_batch(worker, work_dir, [base_fb | fb_cands_1], cex_starts, fb_horizon, stats)

    improving_1 =
      scored_1
      |> Enum.filter(&(rank_key(&1) > rank_key(base_res)))
      |> Enum.sort_by(&rank_key/1, :desc)

    log(
      cfg.quiet,
      "  Stage 3 1-rule: #{length(improving_1)} candidates beat base on CEGAR starts" <>
        if(improving_1 != [],
          do:
            " (best mean_ret=#{fmt_q40(hd(improving_1).mean_ret)} vs base #{fmt_q40(base_res.mean_ret)})",
          else: ""
        )
    )

    # Combine top 1-rule winners into 2-rule candidates
    top_rules = improving_1 |> Enum.take(12) |> Enum.map(& &1.cand.r0)

    fb_cands_2 =
      for {ra, i} <- Enum.with_index(top_rules),
          {rb, j} <- Enum.with_index(top_rules),
          i < j,
          ra.joint_idx != rb.joint_idx or ra.phase_mask != rb.phase_mask do
        %{base: base, r0: ra, r1: rb}
      end

    {scored_2, stats} =
      if fb_cands_2 != [] do
        eval_feedback_batch(worker, work_dir, fb_cands_2, cex_starts, fb_horizon, stats)
      else
        {[], stats}
      end

    # Verify top 6 feedback candidates on ALL 20 starts at H = verify_full_horizon
    verify_pool =
      (improving_1 ++ scored_2)
      |> Enum.sort_by(&rank_key/1, :desc)
      |> Enum.take(6)
      |> Enum.map(& &1.cand)

    if verify_pool == [] do
      {best_phase, %{tested: length(fb_cands_1), improved: false}, stats}
    else
      {fb_full, stats} =
        eval_feedback_batch(
          worker,
          work_dir,
          verify_pool,
          verify_starts,
          cfg.verify_full_horizon,
          stats
        )

      best_fb = fb_full |> Enum.sort_by(&rank_key/1, :desc) |> hd()

      log(
        cfg.quiet,
        "  Stage 3 verify (20 starts x H=#{cfg.verify_full_horizon}): " <>
          "best feedback upright=#{best_fb.upright_count}/#{length(verify_starts)} " <>
          "mean_ret=#{fmt_q40(best_fb.mean_ret)} min_ret=#{fmt_q40(best_fb.min_ret)} " <>
          "vs phase-only upright=#{best_phase.upright_count}/#{length(verify_starts)} " <>
          "mean_ret=#{fmt_q40(best_phase.mean_ret)} min_ret=#{fmt_q40(best_phase.min_ret)}"
      )

      strictly_better =
        is_integer(best_fb.upright_count) and is_integer(best_phase.upright_count) and
          best_fb.upright_count >= best_phase.upright_count and
          best_fb.mean_ret > best_phase.mean_ret and
          best_fb.min_ret >= best_phase.min_ret

      summary = %{
        tested: length(fb_cands_1) + length(fb_cands_2),
        improved: strictly_better,
        best_feedback: best_fb
      }

      if strictly_better do
        {best_fb, summary, stats}
      else
        {best_phase, summary, stats}
      end
    end
  end

  # ---------------------------------------------------------------------------
  # Candidate Representation, Waveforms, and Scoring
  # ---------------------------------------------------------------------------

  defp canonical_waveforms(period) do
    for off <- 0..(period - 1),
        wid <- 0..period,
        lo <- [-1, 0, 1],
        hi <- [-1, 0, 1] do
      wave =
        for phi <- 0..(period - 1) do
          if rem(phi + off, period) < wid, do: lo, else: hi
        end

      %{off: off, wid: wid, lo: lo, hi: hi, wave: wave}
    end
    |> Enum.uniq_by(& &1.wave)
  end

  defp sample_phase_candidates(period, waves, count, rng0) do
    nw = length(waves)
    w_tuple = List.to_tuple(waves)

    # Include structured alternating full-amplitude patterns first (purely generic)
    half = div(period, 2)

    half_waves =
      Enum.filter(waves, fn w -> w.wid == half and w.lo == -1 and w.hi == 1 end)

    structured =
      if half_waves != [] and length(half_waves) <= 4 do
        for _ <- [1],
            hw0 <- Enum.take(half_waves, 2),
            hw1 <- Enum.take(half_waves, 2),
            hw2 <- Enum.take(half_waves, 2),
            hw3 <- Enum.take(half_waves, 2),
            hw4 <- Enum.take(half_waves, 2),
            hw5 <- Enum.take(half_waves, 2) do
          %{period: period, joints: {hw0, hw1, hw2, hw3, hw4, hw5}}
        end
      else
        []
      end

    need = max(count - length(structured), 0)

    {rand_cands, rng_end} =
      Enum.map_reduce(1..need//1, rng0, fn _, r ->
        {js, r2} =
          Enum.map_reduce(0..5, r, fn _, rr ->
            rr2 = lcg_next(rr)
            idx = rem(Bitwise.bsr(rr2, 16), nw)
            {elem(w_tuple, idx), rr2}
          end)

        {%{period: period, joints: List.to_tuple(js)}, r2}
      end)

    {Enum.uniq(structured ++ rand_cands), rng_end}
  end

  defp put_joint_wave(cand, j, w) do
    %{cand | joints: put_elem(cand.joints, j, w)}
  end

  defp select_diverse_elites(scored, limit, min_joint_diff) do
    sorted = Enum.sort_by(scored, &rank_key/1, :desc)

    {picked, _} =
      Enum.reduce(sorted, {[], []}, fn item, {acc, rest} ->
        cond do
          length(acc) >= limit ->
            {acc, rest}

          acc == [] ->
            {[item], rest}

          Enum.all?(acc, fn kept -> joint_diff(kept.cand, item.cand) >= min_joint_diff end) ->
            {[item | acc], rest}

          true ->
            {acc, [item | rest]}
        end
      end)

    picked = Enum.reverse(picked)

    if length(picked) < limit do
      need = limit - length(picked)
      already = MapSet.new(picked, & &1.cand)
      fill = sorted |> Enum.reject(&MapSet.member?(already, &1.cand)) |> Enum.take(need)
      picked ++ fill
    else
      picked
    end
  end

  defp joint_diff(%{joints: a}, %{joints: b}) do
    Enum.count(0..(tuple_size(a) - 1), fn j -> elem(a, j).wave != elem(b, j).wave end)
  end

  defp rank_key(item) do
    all_ok = if item.upright_count == item.num_starts, do: 1, else: 0
    # Combined robust return: 0.4 * min + 0.6 * mean (in Q40 integers)
    robust = div(4 * item.min_ret + 6 * item.mean_ret, 10)
    {all_ok, item.upright_count, item.min_fail_step, robust}
  end

  # Deterministic reset state + (count - 1) perturbed starts in [-0.1, 0.1]^(num_qpos + num_qvel)
  defp build_reset_starts(count, %{num_qpos: nq, num_qvel: nv}) do
    zero = %{qpos: List.duplicate(0, nq), qvel: List.duplicate(0, nv)}

    {perturbed, _} =
      Enum.map_reduce(1..(count - 1)//1, 20_260_001, fn _, rng ->
        {qs, r1} =
          Enum.map_reduce(0..(nq - 1), rng, fn _, r ->
            r2 = lcg_next(r)
            u = Bitwise.band(Bitwise.bsr(r2, 16), 0xFFFFFF) / 0x1000000
            {round((2.0 * u - 1.0) * 0.1 * @scale), r2}
          end)

        {vs, r2} =
          Enum.map_reduce(0..(nv - 1), r1, fn _, r ->
            r3 = lcg_next(r)
            u = Bitwise.band(Bitwise.bsr(r3, 16), 0xFFFFFF) / 0x1000000
            {round((2.0 * u - 1.0) * 0.1 * @scale), r3}
          end)

        {%{qpos: qs, qvel: vs}, r2}
      end)

    [zero | perturbed]
  end

  defp lcg_next(seed) do
    rem(seed * 6_364_136_223_846_793_005 + 1_442_695_040_888_963_407, Bitwise.bsl(1, 64))
  end

  # ---------------------------------------------------------------------------
  # GPU Batch Evaluation (via Persistent Rust wgpu Worker Running Muro WGSL)
  # ---------------------------------------------------------------------------

  defp eval_phase_batch(_worker, _work_dir, [], _starts, _horizon, stats), do: {[], stats}

  defp eval_phase_batch(worker, work_dir, cands, starts, horizon, stats) do
    n_starts = length(starts)
    pairs = for c <- cands, s <- starts, do: {c, s}
    total_lanes = length(pairs)

    {all_results, stats2} =
      pairs
      |> Enum.chunk_every(@max_batch_lanes)
      |> Enum.reduce({[], stats}, fn chunk, {res_acc, st} ->
        bin = Enum.map(chunk, fn {c, s} -> encode_phase_rollout_in(s, c, @pitch_limit_q40) end)

        {chunk_res, gpu_ms} =
          dispatch_worker(worker, work_dir, :phase, horizon, length(chunk), bin)

        st2 = %{
          st
          | env_steps: st.env_steps + length(chunk) * horizon,
            gpu_ms: st.gpu_ms + gpu_ms,
            dispatches: st.dispatches + 1
        }

        {res_acc ++ chunk_res, st2}
      end)

    if length(all_results) != total_lanes do
      raise "GPU worker returned #{length(all_results)} results for #{total_lanes} lanes"
    end

    scored =
      cands
      |> Enum.zip(Enum.chunk_every(all_results, n_starts))
      |> Enum.map(fn {cand, per_start} -> summarize_cand(cand, per_start, :phase) end)

    {scored, %{stats2 | candidates_evaluated: stats2.candidates_evaluated + length(cands)}}
  end

  defp eval_feedback_batch(worker, work_dir, cands, starts, horizon, stats) do
    n_starts = length(starts)
    pairs = for c <- cands, s <- starts, do: {c, s}

    {all_results, stats2} =
      pairs
      |> Enum.chunk_every(@max_batch_lanes)
      |> Enum.reduce({[], stats}, fn chunk, {res_acc, st} ->
        bin = Enum.map(chunk, fn {c, s} -> encode_feedback_rollout_in(s, c, @pitch_limit_q40) end)

        {chunk_res, gpu_ms} =
          dispatch_worker(worker, work_dir, :feedback, horizon, length(chunk), bin)

        st2 = %{
          st
          | env_steps: st.env_steps + length(chunk) * horizon,
            gpu_ms: st.gpu_ms + gpu_ms,
            dispatches: st.dispatches + 1
        }

        {res_acc ++ chunk_res, st2}
      end)

    scored =
      cands
      |> Enum.zip(Enum.chunk_every(all_results, n_starts))
      |> Enum.map(fn {cand, per_start} -> summarize_cand(cand, per_start, :feedback) end)

    {scored, %{stats2 | candidates_evaluated: stats2.candidates_evaluated + length(cands)}}
  end

  defp summarize_cand(cand, per_start, kind) do
    n = length(per_start)
    rets = Enum.map(per_start, & &1.ret)
    upright_count = Enum.count(per_start, &(&1.first_fail == 0))

    min_fail =
      per_start
      |> Enum.map(fn r -> if r.first_fail == 0, do: 1_000_000, else: r.first_fail end)
      |> Enum.min()

    %{
      kind: kind,
      cand: cand,
      num_starts: n,
      upright_count: upright_count,
      min_fail_step: min_fail,
      mean_ret: div(Enum.sum(rets), n),
      min_ret: Enum.min(rets),
      max_pitch: per_start |> Enum.map(& &1.max_pitch) |> Enum.max(),
      mean_final_x: div(per_start |> Enum.map(& &1.final_x) |> Enum.sum(), n),
      per_start: per_start
    }
  end

  # Binary encoders matching Muro's emitted WGSL struct layouts exactly
  defp encode_i128(v) do
    u = if v < 0, do: v + Bitwise.bsl(1, 128), else: v
    <<u::little-unsigned-128>>
  end

  defp encode_hc_state(%{qpos: qs, qvel: vs}) do
    [Enum.map(qs, &encode_i128/1), Enum.map(vs, &encode_i128/1), <<0::little-unsigned-32>>]
  end

  defp pack_joint_u32(%{off: off, wid: wid, lo: lo, hi: hi}) do
    Bitwise.bor(
      off,
      Bitwise.bor(
        Bitwise.bsl(wid, 4),
        Bitwise.bor(Bitwise.bsl(lo + 1, 8), Bitwise.bsl(hi + 1, 10))
      )
    )
  end

  defp encode_phase_policy(%{period: p, joints: joints}) do
    [
      <<p::little-unsigned-32>>,
      Enum.map(Tuple.to_list(joints), fn j -> <<pack_joint_u32(j)::little-unsigned-32>> end)
    ]
  end

  defp encode_feedback_rule(r) do
    [
      <<r.dim0::little-unsigned-32, r.w0::little-signed-64, r.dim1::little-unsigned-32,
        r.w1::little-signed-64>>,
      encode_i128(r.thr),
      <<r.phase_mask::little-unsigned-32, r.joint_idx::little-unsigned-32,
        r.override_code::little-unsigned-32>>
    ]
  end

  defp encode_phase_rollout_in(state, pol, pitch_limit) do
    [encode_hc_state(state), encode_phase_policy(pol), encode_i128(pitch_limit)]
  end

  defp encode_feedback_rollout_in(state, %{base: base, r0: r0, r1: r1}, pitch_limit) do
    [
      encode_hc_state(state),
      encode_phase_policy(base),
      encode_feedback_rule(r0),
      encode_feedback_rule(r1),
      encode_i128(pitch_limit)
    ]
  end

  @doc false
  def decode_worker_results(bin) do
    for <<ret::little-signed-128, max_pitch::little-unsigned-128, first_fail::little-unsigned-32,
          final_x::little-signed-128, final_st::little-unsigned-32 <- bin>> do
      %{
        ret: ret,
        max_pitch: max_pitch,
        first_fail: first_fail,
        final_x: final_x,
        final_st: final_st
      }
    end
  end

  # ---------------------------------------------------------------------------
  # Persistent Rust wgpu Worker Management (ZERO hand-written physics!)
  # ---------------------------------------------------------------------------

  defp start_worker(work_dir, crate_name, schema, quiet) do
    bin_dir = Path.join(work_dir, "src/bin")
    File.mkdir_p!(bin_dir)

    File.write!(
      Path.join(bin_dir, "muro_hc_gpu_worker.rs"),
      worker_rust_src(crate_name, schema)
    )

    target_dir = Path.join(System.tmp_dir!(), "muro_gpu_target")
    File.mkdir_p!(target_dir)
    env = [{"CARGO_TARGET_DIR", target_dir}]

    log(quiet, "muro.synth (gpu-rollout): building persistent wgpu worker...")

    case System.cmd("cargo", ["build", "--release", "--bin", "muro_hc_gpu_worker", "-j", "2"],
           cd: work_dir,
           env: env,
           stderr_to_stdout: true
         ) do
      {out, status} when status != 0 ->
        {:error, "failed to build wgpu worker:\n#{out}"}

      {_out, 0} ->
        exe = Path.join([target_dir, "release", "muro_hc_gpu_worker"])

        port =
          Port.open({:spawn_executable, exe}, [
            :binary,
            :exit_status,
            {:line, 65_536}
          ])

        case recv_worker_line(port, 120_000) do
          {:ok, "READY " <> info} ->
            log(quiet, "muro.synth (gpu-rollout): GPU worker ready (#{info})")
            {:ok, %{port: port}}

          {:ok, "NO_GPU"} ->
            stop_worker(%{port: port})
            {:error, "no WebGPU/Metal GPU adapter available"}

          {:ok, other} ->
            stop_worker(%{port: port})
            {:error, "unexpected GPU worker startup line: #{other}"}

          {:error, reason} ->
            stop_worker(%{port: port})
            {:error, "GPU worker startup failed: #{inspect(reason)}"}
        end
    end
  end

  defp dispatch_worker(%{port: port}, work_dir, kind, horizon, lanes, iolist) do
    tag = System.unique_integer([:positive])
    in_path = Path.join(work_dir, "batch_in_#{tag}.bin")
    out_path = Path.join(work_dir, "batch_out_#{tag}.bin")
    File.write!(in_path, iolist)

    cmd =
      case kind do
        :phase -> "PHASE #{horizon} #{lanes} #{in_path} #{out_path}\n"
        :feedback -> "FEEDBACK #{horizon} #{lanes} #{in_path} #{out_path}\n"
      end

    Port.command(port, cmd)

    try do
      case recv_worker_line(port, 300_000) do
        {:ok, "OK " <> rest} ->
          gpu_ms =
            case String.split(rest) do
              [ms_str | _] -> String.to_float(ms_str)
              _ -> 0.0
            end

          bin = File.read!(out_path)
          {decode_worker_results(bin), gpu_ms}

        {:ok, other} ->
          raise "GPU worker error: #{other}"

        {:error, reason} ->
          raise "GPU worker failed: #{inspect(reason)}"
      end
    after
      File.rm(in_path)
      File.rm(out_path)
    end
  end

  defp recv_worker_line(port, timeout) do
    receive do
      {^port, {:data, {:eol, line}}} ->
        if String.starts_with?(line, "adapter:") or
             String.starts_with?(line, "device_type:") or
             String.starts_with?(line, "backend:") do
          recv_worker_line(port, timeout)
        else
          {:ok, line}
        end

      {^port, {:exit_status, status}} ->
        {:error, {:exit_status, status}}
    after
      timeout -> {:error, :timeout}
    end
  end

  defp stop_worker(%{port: port}) do
    if Port.info(port) != nil do
      try do
        Port.command(port, "QUIT\n")
        Port.close(port)
      catch
        _, _ -> :ok
      end
    end
  end

  @doc false
  def worker_rust_src(crate_name, schema \\ @default_hc_schema)
      when is_binary(crate_name) and is_map(schema) do
    """
    use #{crate_name}::{
        kernel_vm_bc, kernel_vm_wgsl, FeedbackRolloutInW, Gpu, PhaseRolloutInW, RolloutOutW,
    };

    const _: () = {
        assert!(PhaseRolloutInW::WORDS == #{schema.phase_in_words});
        assert!(FeedbackRolloutInW::WORDS == #{schema.feedback_in_words});
        assert!(RolloutOutW::WORDS == #{schema.rollout_out_words});
    };
    """ <>
      ~S"""
      use std::fs;
      use std::io::{self, BufRead, Write};
      use std::time::Instant;

      fn make_pipeline(
          dev: &wgpu::Device,
          bgl: &wgpu::BindGroupLayout,
          label: &str,
          wgsl: &str,
      ) -> wgpu::ComputePipeline {
          let module = dev.create_shader_module(wgpu::ShaderModuleDescriptor {
              label: Some(label),
              source: wgpu::ShaderSource::Wgsl(wgsl.into()),
          });
          let pl = dev.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
              label: Some(label),
              bind_group_layouts: &[Some(bgl)],
              immediate_size: 0,
          });
          dev.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
              label: Some(label),
              layout: Some(&pl),
              module: &module,
              entry_point: Some("main"),
              compilation_options: Default::default(),
              cache: None,
          })
      }

      fn parse_arena_words(src: &str) -> u32 {
          for line in src.lines() {
              let t = line.trim();
              if let Some(rest) = t.strip_prefix("const MURO_ARENA_WORDS: u32 = ") {
                  if let Some(num) = rest.strip_suffix("u;") {
                      if let Ok(v) = num.parse::<u32>() {
                          return v;
                      }
                  }
              }
          }
          assert!(
              !src.contains("var<storage, read_write> muro_arena"),
              "shader declares muro_arena without MURO_ARENA_WORDS"
          );
          0
      }

      fn make_bgl(dev: &wgpu::Device, has_arena: bool, has_vm: bool) -> wgpu::BindGroupLayout {
          let mut entries = vec![
              wgpu::BindGroupLayoutEntry {
                  binding: 0,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Uniform,
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              },
              wgpu::BindGroupLayoutEntry {
                  binding: 1,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Storage { read_only: true },
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              },
              wgpu::BindGroupLayoutEntry {
                  binding: 2,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Storage { read_only: false },
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              },
          ];
          if has_arena {
              entries.push(wgpu::BindGroupLayoutEntry {
                  binding: 3,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Storage { read_only: false },
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              });
          }
          if has_vm {
              entries.push(wgpu::BindGroupLayoutEntry {
                  binding: 4,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Storage { read_only: true },
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              });
              entries.push(wgpu::BindGroupLayoutEntry {
                  binding: 5,
                  visibility: wgpu::ShaderStages::COMPUTE,
                  ty: wgpu::BindingType::Buffer {
                      ty: wgpu::BufferBindingType::Storage { read_only: false },
                      has_dynamic_offset: false,
                      min_binding_size: None,
                  },
                  count: None,
              });
          }
          dev.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
              label: Some("hc_rollout_bgl"),
              entries: &entries,
          })
      }

      fn dispatch(
          gpu: &Gpu,
          bgl: &wgpu::BindGroupLayout,
          pipe: &wgpu::ComputePipeline,
          arena_words: u32,
          vm_bc_buf: Option<&wgpu::Buffer>,
          horizon: u32,
          lanes: u32,
          in_bytes: &[u8],
      ) -> (Vec<u8>, f64) {
          let dev = gpu.wgpu_device();
          let q = gpu.wgpu_queue();
          let u_bytes: Vec<u8> = [lanes, horizon, 0u32, 0u32]
              .iter()
              .flat_map(|w| w.to_le_bytes())
              .collect();
          let out_words = lanes
              .checked_mul(u32::try_from(RolloutOutW::WORDS).expect("RolloutOutW::WORDS fits in u32"))
              .expect("output word count fits in u32");
          let out_bytes_len = u64::from(out_words)
              .checked_mul(4)
              .expect("output byte size fits in u64");

          let ub = dev.create_buffer(&wgpu::BufferDescriptor {
              label: Some("u"),
              size: 16,
              usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
              mapped_at_creation: false,
          });
          let ib = dev.create_buffer(&wgpu::BufferDescriptor {
              label: Some("in"),
              size: in_bytes.len().max(4) as u64,
              usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
              mapped_at_creation: false,
          });
          let ob = dev.create_buffer(&wgpu::BufferDescriptor {
              label: Some("out"),
              size: out_bytes_len.max(4),
              usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
              mapped_at_creation: false,
          });
          let ab = if arena_words > 0 {
              let arena_total_words = lanes
                  .checked_mul(arena_words)
                  .expect("arena word count fits in u32");
              let arena_bytes = u64::from(arena_total_words)
                  .checked_mul(4)
                  .expect("arena byte size fits in u64");
              Some(dev.create_buffer(&wgpu::BufferDescriptor {
                  label: Some("arena"),
                  size: arena_bytes.max(4),
                  usage: wgpu::BufferUsages::STORAGE,
                  mapped_at_creation: false,
              }))
          } else {
              None
          };
          let vm_st = if vm_bc_buf.is_some() {
              Some(dev.create_buffer(&wgpu::BufferDescriptor {
                  label: Some("vm_status"),
                  size: 12,
                  usage: wgpu::BufferUsages::STORAGE
                      | wgpu::BufferUsages::COPY_DST
                      | wgpu::BufferUsages::COPY_SRC,
                  mapped_at_creation: false,
              }))
          } else {
              None
          };
          let vm_stg = if vm_bc_buf.is_some() {
              Some(dev.create_buffer(&wgpu::BufferDescriptor {
                  label: Some("vm_status_stg"),
                  size: 4,
                  usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
                  mapped_at_creation: false,
              }))
          } else {
              None
          };
          let stg = dev.create_buffer(&wgpu::BufferDescriptor {
              label: Some("stg"),
              size: out_bytes_len.max(4),
              usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
              mapped_at_creation: false,
          });
          q.write_buffer(&ub, 0, &u_bytes);
          q.write_buffer(&ib, 0, in_bytes);

          let mut bg_entries = vec![
              wgpu::BindGroupEntry { binding: 0, resource: ub.as_entire_binding() },
              wgpu::BindGroupEntry { binding: 1, resource: ib.as_entire_binding() },
              wgpu::BindGroupEntry { binding: 2, resource: ob.as_entire_binding() },
          ];
          if let Some(ref arena_buf) = ab {
              bg_entries.push(wgpu::BindGroupEntry {
                  binding: 3,
                  resource: arena_buf.as_entire_binding(),
              });
          }
          if let (Some(bc_buf), Some(ref st_buf)) = (vm_bc_buf, &vm_st) {
              bg_entries.push(wgpu::BindGroupEntry {
                  binding: 4,
                  resource: bc_buf.as_entire_binding(),
              });
              bg_entries.push(wgpu::BindGroupEntry {
                  binding: 5,
                  resource: st_buf.as_entire_binding(),
              });
          }
          let bg = dev.create_bind_group(&wgpu::BindGroupDescriptor {
              label: None,
              layout: bgl,
              entries: &bg_entries,
          });

          let groups = lanes.div_ceil(64);
          let gx = groups.min(65535);
          let gy = groups.div_ceil(65535).max(1);

          let t0 = Instant::now();
          if let (Some(ref st_buf), Some(ref st_stg)) = (&vm_st, &vm_stg) {
              let default_budget: u32 = if gpu.device_type() == "Cpu" { 2_000_000 } else { 131_072 };
              let budget: u32 = std::env::var("MURO_VM_STEP_BUDGET")
                  .ok()
                  .and_then(|s| s.parse::<u32>().ok())
                  .filter(|&v| v > 0)
                  .unwrap_or(default_budget);
              let mut resume: u32 = 0;
              loop {
                  let st_bytes: Vec<u8> = [resume, 0u32, budget]
                      .iter()
                      .flat_map(|w| w.to_le_bytes())
                      .collect();
                  q.write_buffer(st_buf, 0, &st_bytes);
                  let mut enc =
                      dev.create_command_encoder(&wgpu::CommandEncoderDescriptor { label: None });
                  {
                      let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                      pass.set_pipeline(pipe);
                      pass.set_bind_group(0, &bg, &[]);
                      pass.dispatch_workgroups(gx, gy, 1);
                  }
                  enc.copy_buffer_to_buffer(st_buf, 4, st_stg, 0, 4);
                  let sub = q.submit([enc.finish()]);
                  let _ = dev.poll(wgpu::PollType::Wait {
                      submission_index: sub,
                      timeout: None,
                  });
                  let slice = st_stg.slice(..);
                  let (tx, rx) = std::sync::mpsc::channel();
                  slice.map_async(wgpu::MapMode::Read, move |r| {
                      let _ = tx.send(r);
                  });
                  let _ = dev.poll(wgpu::PollType::Wait {
                      submission_index: None,
                      timeout: None,
                  });
                  rx.recv().expect("status map recv").expect("status map ok");
                  let view = slice.get_mapped_range().expect("status mapped range");
                  let pending = u32::from_le_bytes([view[0], view[1], view[2], view[3]]);
                  drop(view);
                  st_stg.unmap();
                  if pending == 0 {
                      break;
                  }
                  resume = 1;
              }
              let mut enc =
                  dev.create_command_encoder(&wgpu::CommandEncoderDescriptor { label: None });
              enc.copy_buffer_to_buffer(&ob, 0, &stg, 0, out_bytes_len);
              let sub = q.submit([enc.finish()]);
              let _ = dev.poll(wgpu::PollType::Wait {
                  submission_index: sub,
                  timeout: None,
              });
          } else {
              let mut enc = dev.create_command_encoder(&wgpu::CommandEncoderDescriptor { label: None });
              {
                  let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
                  pass.set_pipeline(pipe);
                  pass.set_bind_group(0, &bg, &[]);
                  pass.dispatch_workgroups(gx, gy, 1);
              }
              enc.copy_buffer_to_buffer(&ob, 0, &stg, 0, out_bytes_len);
              let sub = q.submit([enc.finish()]);
              let _ = dev.poll(wgpu::PollType::Wait {
                  submission_index: sub,
                  timeout: None,
              });
          }
          let gpu_ms = t0.elapsed().as_secs_f64() * 1000.0;

          let slice = stg.slice(..);
          let (tx, rx) = std::sync::mpsc::channel();
          slice.map_async(wgpu::MapMode::Read, move |r| {
              let _ = tx.send(r);
          });
          let _ = dev.poll(wgpu::PollType::Wait {
              submission_index: None,
              timeout: None,
          });
          rx.recv().expect("map recv").expect("map ok");
          let view = slice.get_mapped_range().expect("mapped range");
          let mut summary = Vec::with_capacity((lanes as usize) * 56);
          let stride = RolloutOutW::WORDS * 4;
          for i in 0..(lanes as usize) {
              let rec = &view[i * stride..(i + 1) * stride];
      """ <>
      """
              // Summary byte offsets derived from the book's RolloutOutW and HCStateW definitions.
              summary.extend_from_slice(&rec[#{schema.ret_byte_off}..#{schema.ret_byte_off + 16}]); // ret i128 (16B)
              summary.extend_from_slice(&rec[#{schema.max_pitch_byte_off}..#{schema.max_pitch_byte_off + 16}]); // max_pitch u128 (16B)
              summary.extend_from_slice(&rec[#{schema.first_fail_byte_off}..#{schema.first_fail_byte_off + 4}]); // first_fail u32 (4B)
              summary.extend_from_slice(&rec[#{schema.final_x_byte_off}..#{schema.final_x_byte_off + 16}]); // final_x i128 (16B)
              summary.extend_from_slice(&rec[#{schema.final_st_byte_off}..#{schema.final_st_byte_off + 4}]); // final_st u32 (4B)
      """ <>
      ~S"""
          }
          drop(view);
          stg.unmap();
          (summary, gpu_ms)
      }

      fn main() {
          let gpu = match Gpu::open() {
              Some(g) => g,
              None => {
                  println!("NO_GPU");
                  let _ = io::stdout().flush();
                  return;
              }
          };
          let dev = gpu.wgpu_device();
          let q = gpu.wgpu_queue();
          let prefer_vm = match std::env::var("MURO_WGSL_USE_VM").ok().as_deref() {
              Some("1") => true,
              Some("0") => false,
              _ => gpu.device_type() == "Cpu" || gpu.backend() == "Gl",
          };
          let (phase_wgsl, phase_bc): (&'static str, &'static [u8]) =
              if prefer_vm && !kernel_vm_bc("batchRolloutPhaseHCW").is_empty() {
                  (
                      kernel_vm_wgsl("batchRolloutPhaseHCW")
                          .unwrap_or(include_str!("../../kernels/batchRolloutPhaseHCW.wgsl")),
                      kernel_vm_bc("batchRolloutPhaseHCW"),
                  )
              } else {
                  (include_str!("../../kernels/batchRolloutPhaseHCW.wgsl"), &[])
              };
          let phase_arena = parse_arena_words(phase_wgsl);
          let phase_bc_buf = if !phase_bc.is_empty() {
              let b = dev.create_buffer(&wgpu::BufferDescriptor {
                  label: Some("phase_vm_bc"),
                  size: phase_bc.len().max(4) as u64,
                  usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
                  mapped_at_creation: false,
              });
              q.write_buffer(&b, 0, phase_bc);
              Some(b)
          } else {
              None
          };
          let phase_bgl = make_bgl(dev, phase_arena > 0, !phase_bc.is_empty());
          let (fb_wgsl, fb_bc): (&'static str, &'static [u8]) =
              if prefer_vm && !kernel_vm_bc("batchRolloutFeedbackHCW").is_empty() {
                  (
                      kernel_vm_wgsl("batchRolloutFeedbackHCW")
                          .unwrap_or(include_str!("../../kernels/batchRolloutFeedbackHCW.wgsl")),
                      kernel_vm_bc("batchRolloutFeedbackHCW"),
                  )
              } else {
                  (include_str!("../../kernels/batchRolloutFeedbackHCW.wgsl"), &[])
              };
          let fb_arena = parse_arena_words(fb_wgsl);
          let fb_bc_buf = if !fb_bc.is_empty() {
              let b = dev.create_buffer(&wgpu::BufferDescriptor {
                  label: Some("fb_vm_bc"),
                  size: fb_bc.len().max(4) as u64,
                  usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
                  mapped_at_creation: false,
              });
              q.write_buffer(&b, 0, fb_bc);
              Some(b)
          } else {
              None
          };
          let fb_bgl = make_bgl(dev, fb_arena > 0, !fb_bc.is_empty());

          let t0 = Instant::now();
          let phase_pipe = make_pipeline(
              dev,
              &phase_bgl,
              "batchRolloutPhaseHCW",
              phase_wgsl,
          );
          let mut fb_pipe: Option<wgpu::ComputePipeline> = None;
          let compile_ms = t0.elapsed().as_secs_f64() * 1000.0;
          println!(
              "READY phase_compile_ms={:.1} in_words={}/{}",
              compile_ms,
              PhaseRolloutInW::WORDS,
              FeedbackRolloutInW::WORDS
          );
          let _ = io::stdout().flush();

          let stdin = io::stdin();
          for line in stdin.lock().lines() {
              let line = match line {
                  Ok(l) => l,
                  Err(_) => break,
              };
              let parts: Vec<&str> = line.split_whitespace().collect();
              if parts.is_empty() {
                  continue;
              }
              match parts[0] {
                  "QUIT" => break,
                  "PHASE" if parts.len() == 5 => {
                      let horizon: u32 = parts[1].parse().expect("horizon");
                      let lanes: u32 = parts[2].parse().expect("lanes");
                      let in_bytes = fs::read(parts[3]).expect("read in");
                      let (summary, ms) = dispatch(&gpu, &phase_bgl, &phase_pipe, phase_arena, phase_bc_buf.as_ref(), horizon, lanes, &in_bytes);
                      fs::write(parts[4], &summary).expect("write out");
                      println!("OK {:.3}", ms);
                      let _ = io::stdout().flush();
                  }
                  "FEEDBACK" if parts.len() == 5 => {
                      let horizon: u32 = parts[1].parse().expect("horizon");
                      let lanes: u32 = parts[2].parse().expect("lanes");
                      let pipe = fb_pipe.get_or_insert_with(|| {
                          make_pipeline(
                              dev,
                              &fb_bgl,
                              "batchRolloutFeedbackHCW",
                              fb_wgsl,
                          )
                      });
                      let in_bytes = fs::read(parts[3]).expect("read in");
                      let (summary, ms) = dispatch(&gpu, &fb_bgl, pipe, fb_arena, fb_bc_buf.as_ref(), horizon, lanes, &in_bytes);
                      fs::write(parts[4], &summary).expect("write out");
                      println!("OK {:.3}", ms);
                      let _ = io::stdout().flush();
                  }
                  _ => {
                      println!("ERR unknown command");
                      let _ = io::stdout().flush();
                  }
              }
          }
      }
      """
  end

  # ---------------------------------------------------------------------------
  # PolicyProg Book Generation & Checker Gate
  # ---------------------------------------------------------------------------

  @doc false
  def finalize_result(path, anchor, regen_cmd, checker, fuel, search) do
    best = search.best
    env_import = rel_path(anchor, path)
    book_src = render_policy_book(env_import, regen_cmd, search)

    # Gate acceptance strictly on Muro's checker at default fuel inside a
    # dedicated temporary directory (never touching cwd or anchor) while
    # preserving relative imports back to the environment book.
    hex = Base.encode16(:crypto.strong_rand_bytes(6), case: :lower)

    check_dir =
      Path.join(
        System.tmp_dir!(),
        "muro_hc_synth_check_#{System.unique_integer([:positive])}_#{hex}"
      )

    File.mkdir_p!(check_dir)

    check_res =
      try do
        check_import = rel_path(check_dir, path)
        check_src = render_policy_book(check_import, regen_cmd, search)
        tmp_book = Path.join(check_dir, "policy_check.muro")
        File.write!(tmp_book, check_src)
        checker.(tmp_book, fuel)
      after
        File.rm_rf!(check_dir)
      end

    case check_res do
      :ok ->
        lines = build_report_lines(search)

        {:ok,
         %{
           # Honest status: no CSH-RL CoindHomo optimality certificate derived yet;
           # policy book checks at default fuel with zero axioms and zero holes.
           status: :policy,
           program: format_program_tag(best),
           book: book_src,
           versions: [search.stats.candidates_evaluated, 1],
           cex:
             Enum.map(search.cex_log, fn c ->
               %{
                 carrier: [c.start_idx],
                 predicted: nil,
                 oracle: nil,
                 fed: true,
                 pair: nil,
                 agrees: nil,
                 reason: c.reason
               }
             end),
           certificate: nil,
           considered: search.stats.candidates_evaluated,
           enum_ms: search.stats.elapsed_ms,
           gpu_search: %{
             env_steps: search.stats.env_steps,
             dispatches: search.stats.dispatches,
             gpu_ms: Float.round(search.stats.gpu_ms, 1),
             wall_steps_per_sec: Float.round(search.stats.wall_steps_per_sec, 1),
             gpu_steps_per_sec: Float.round(search.stats.gpu_steps_per_sec, 1),
             cegar_rounds: search.stats.cegar_rounds,
             verify_starts: search.verify_starts_count,
             verify_horizon: search.verify_full_horizon,
             upright_starts: best.upright_count,
             mean_return: Float.round(best.mean_ret / @scale, 4),
             min_return: Float.round(best.min_ret / @scale, 4),
             max_abs_pitch: Float.round(best.max_pitch / @scale, 4),
             mean_vx:
               Float.round(best.mean_final_x / @scale / (search.verify_full_horizon * 0.05), 4)
           },
           lines: lines
         }}

      {:error, msg} ->
        {:error, :book, "synthesized policy book failed muro.check: #{msg}"}
    end
  end

  defp format_program_tag(%{kind: :phase, cand: c}), do: {:hc_phase, c}
  defp format_program_tag(%{kind: :feedback, cand: c}), do: {:hc_feedback, c}

  @doc false
  def render_program_summary({:hc_phase, %{period: p, joints: js}}) do
    parts =
      js
      |> Tuple.to_list()
      |> Enum.with_index()
      |> Enum.map_join("; ", fn {w, j} ->
        "j#{j}: off=#{w.off} wid=#{w.wid} lo=#{w.lo} hi=#{w.hi}"
      end)

    "phase-clock(P=#{p}) [#{parts}]"
  end

  def render_program_summary({:hc_feedback, %{base: base, r0: r0, r1: r1}}) do
    render_program_summary({:hc_phase, base}) <>
      " + feedback(r0: dim=#{r0.dim0} w=#{r0.w0} thr=#{fmt_q40(r0.thr)} mask=#{r0.phase_mask} j=#{r0.joint_idx}->#{r0.override_code}; " <>
      "r1: dim=#{r1.dim0} w=#{r1.w0} thr=#{fmt_q40(r1.thr)} mask=#{r1.phase_mask} j=#{r1.joint_idx}->#{r1.override_code})"
  end

  defp build_report_lines(search) do
    b = search.best
    st = search.stats

    [
      "gpu-rollout CEGIS/CEGAR: found #{render_program_summary(format_program_tag(b))}",
      "search: #{st.candidates_evaluated} candidates, #{st.env_steps} GPU env steps in #{Float.round(st.elapsed_ms / 1000.0, 2)}s " <>
        "(#{round(st.wall_steps_per_sec)} wall steps/s, #{round(st.gpu_steps_per_sec)} GPU kernel steps/s, #{st.cegar_rounds} CEGAR rounds)",
      "verify (#{search.verify_starts_count} starts x #{search.verify_full_horizon} steps): " <>
        "upright=#{b.upright_count}/#{search.verify_starts_count}, " <>
        "mean_return=#{fmt_q40(b.mean_ret)}, min_return=#{fmt_q40(b.min_ret)}, " <>
        "max_abs_pitch=#{fmt_q40(b.max_pitch)}, mean_vx=#{fmt_vx(b.mean_final_x, search.verify_full_horizon)} m/s",
      "certificate: CoindHomo optimality is not derivable for the 17D HalfCheetah Q40 environment; policy book checked without optimality proof"
    ]
  end

  @doc false
  def render_policy_book(env_import, regen_cmd, search) do
    best = search.best
    st = search.stats
    base = if best.kind == :phase, do: best.cand, else: best.cand.base
    p = base.period
    js = Tuple.to_list(base.joints)

    regen_line =
      if is_binary(regen_cmd) do
        "-- Regenerate with:\n--   #{regen_cmd}\n"
      else
        ""
      end

    joint_prog_terms =
      Enum.map(js, fn w ->
        "jointWaveProg #{w.off} #{w.wid} #{torque_ctor(w.lo)} #{torque_ctor(w.hi)}"
      end)

    packed_u32s = Enum.map(js, fn w -> "toU32 #{pack_joint_u32(w)}" end)

    if best.kind == :feedback do
      render_feedback_policy_book(
        env_import,
        regen_line,
        search,
        best,
        st,
        p,
        joint_prog_terms,
        packed_u32s
      )
    else
      render_phase_policy_book(
        env_import,
        regen_line,
        search,
        best,
        st,
        p,
        joint_prog_terms,
        packed_u32s
      )
    end
  end

  defp render_phase_policy_book(
         env_import,
         regen_line,
         search,
         best,
         st,
         p,
         joint_prog_terms,
         packed_u32s
       ) do
    phase_eq_types =
      Enum.map(0..(p - 1), fn phi ->
        "{actionWToCode (evalPolicyPhase #{phi} synthPolicyProg) ≡ evalPhasePolicyCodeW (toU32 #{phi}) synthPhasePolicyW : U32}"
      end)

    phase_eq_ty = join_prod(phase_eq_types)
    phase_eq_val = join_refl_pair(p)

    """
    -- Synthesized HalfCheetah-v5 Q40 PolicyProg book.
    -- Method: Muro-native GPU-batched CEGIS + CEGAR search over the Muro
    -- WGSL HalfCheetah environment (no outside simulator or RL library in the loop).
    --
    -- Found policy: #{render_program_summary(format_program_tag(best))}
    -- Search summary: #{st.candidates_evaluated} candidates, #{st.env_steps} GPU env steps, #{st.cegar_rounds} CEGAR rounds.
    -- Verified on #{search.verify_starts_count} perturbed starts x #{search.verify_full_horizon} steps (Muro Q40 model):
    --   upright=#{best.upright_count}/#{search.verify_starts_count}, mean_return=#{fmt_q40(best.mean_ret)}, min_return=#{fmt_q40(best.min_ret)}, max_abs_pitch=#{fmt_q40(best.max_pitch)}.
    -- Status: policy found by Muro search; global CSH-RL (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) CoindHomo optimality is not yet proved.
    -- Zero axioms, zero holes.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.

    import "#{env_import}"

    -- ---------------------------------------------------------------------------
    -- 1. Phase-Clock PolicyProg Representation and Evaluator
    -- ---------------------------------------------------------------------------

    data JointWaveProg : Type where
      jointWaveProg :
        Π (+ off : Nat) → Π (+ wid : Nat) →
        Π (+ lo : JointTorqueW) → Π (+ hi : JointTorqueW) → JointWaveProg

    data PolicyProg : Type where
      phaseClockProg :
        Π (+ period : Nat) →
        Π (+ j0 : JointWaveProg) → Π (+ j1 : JointWaveProg) → Π (+ j2 : JointWaveProg) →
        Π (+ j3 : JointWaveProg) → Π (+ j4 : JointWaveProg) → Π (+ j5 : JointWaveProg) → PolicyProg

    def natLtW : run Π (+ a : Nat) → Π (+ b : Nat) → WBool :=
      λ (+ a : Nat) →
        match a motive (λ _ → Π (+ b : Nat) → WBool)
          | 0 => λ (+ b : Nat) →
              match b motive (λ _ → WBool) | 0 => wfalse | suc _ => wtrue
          | suc a1 => λ (+ b : Nat) →
              match b motive (λ _ → WBool) | 0 => wfalse | suc b1 => natLtW a1 b1

    def natSubW : run Π (+ a : Nat) → Π (+ b : Nat) → Nat :=
      λ (+ a : Nat) →
        match a motive (λ _ → Π (+ b : Nat) → Nat)
          | 0 => λ (+ _ : Nat) → 0
          | suc a1 => λ (+ b : Nat) →
              match b motive (λ _ → Nat) | 0 => suc a1 | suc b1 => natSubW a1 b1

    def evalJointWaveProg : run Π (+ phi : Nat) → Π (+ period : Nat) → Π (+ jw : JointWaveProg) → JointTorqueW :=
      λ (+ phi : Nat) → λ (+ period : Nat) → λ (+ jw : JointWaveProg) →
        match jw motive (λ _ → JointTorqueW)
          | jointWaveProg off wid lo hi =>
              (λ (+ sum : Nat) →
              (λ (+ r : Nat) →
                match (natLtW r wid) motive (λ _ → JointTorqueW)
                  | wtrue => lo
                  | wfalse => hi)
              (match (natLtW sum period) motive (λ _ → Nat)
                | wtrue => sum
                | wfalse => natSubW sum period))
              (plus phi off)

    def evalPolicyPhase : run Π (+ phi : Nat) → Π (+ prog : PolicyProg) → ActionW :=
      λ (+ phi : Nat) → λ (+ prog : PolicyProg) →
        match prog motive (λ _ → ActionW)
          | phaseClockProg period j0 j1 j2 j3 j4 j5 =>
              mkActW
                (evalJointWaveProg phi period j0)
                (evalJointWaveProg phi period j1)
                (evalJointWaveProg phi period j2)
                (evalJointWaveProg phi period j3)
                (evalJointWaveProg phi period j4)
                (evalJointWaveProg phi period j5)

    -- ---------------------------------------------------------------------------
    -- 2. Synthesized HalfCheetah PolicyProg and Packed GPU Policy
    -- ---------------------------------------------------------------------------

    def synthPolicyPeriod : run Nat := #{p}

    def synthPolicyProg : run PolicyProg :=
      phaseClockProg #{p}
        (#{Enum.at(joint_prog_terms, 0)})
        (#{Enum.at(joint_prog_terms, 1)})
        (#{Enum.at(joint_prog_terms, 2)})
        (#{Enum.at(joint_prog_terms, 3)})
        (#{Enum.at(joint_prog_terms, 4)})
        (#{Enum.at(joint_prog_terms, 5)})

    def synthPhasePolicyW : run PhasePolicyW :=
      phasePolicyW (toU32 #{p})
        (#{Enum.at(packed_u32s, 0)}) (#{Enum.at(packed_u32s, 1)}) (#{Enum.at(packed_u32s, 2)})
        (#{Enum.at(packed_u32s, 3)}) (#{Enum.at(packed_u32s, 4)}) (#{Enum.at(packed_u32s, 5)})

    def evalPolicyAt : run Π (+ phi : U32) → Π (+ s : HCStateW) → U32 :=
      λ (+ phi : U32) → λ (+ s : HCStateW) →
        evalPhasePolicyCodeW phi synthPhasePolicyW

    def batchSynthRollout : run Π (- n : Nat) → Π (+ horizon : Nat) → Π (states : Vec HCStateW n) → Vec RolloutOutW n :=
      λ (- n : Nat) → λ (+ horizon : Nat) → λ (states : Vec HCStateW n) →
        gmap HCStateW RolloutOutW n
          (λ (s : HCStateW) →
            rolloutPhasePolicyW horizon (phaseRolloutInW s synthPhasePolicyW wOne))
          states

    def batchSynthPolicyCode : run Π (- n : Nat) → Π (phis : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (phis : Vec U32 n) →
        gmap U32 U32 n (λ (phi : U32) → evalPhasePolicyCodeW phi synthPhasePolicyW) phis

    -- ---------------------------------------------------------------------------
    -- 3. Checked Structural Agreement Evidence (Zero Axioms, Zero Holes)
    -- ---------------------------------------------------------------------------

    def synth-policy-period-eq : evidence {synthPolicyPeriod ≡ #{p} : Nat} := refl

    def synth-policy-agrees-gpu-all-phases : evidence
        #{phase_eq_ty} :=
      #{phase_eq_val}

    def c-vec-suc-eta : evidence Π (- A : Type) → Π (- m : Nat) → Π (xs : Vec A (suc m)) →
        {xs ≡ vcons m (vhead A m xs) (vtail A m xs) : Vec A (suc m)} :=
      λ (- A : Type) → λ (- m : Nat) → λ (xs : Vec A (suc m)) →
        match xs motive (λ (k : Nat) → λ (vs : Vec A k) →
          (match k motive (λ (q : Nat) → Vec A q → Type)
            | 0 => λ (_ : Vec A 0) → Unit
            | suc q => λ (vs1 : Vec A (suc q)) →
                {vs1 ≡ vcons q (vhead A q vs1) (vtail A q vs1) : Vec A (suc q)}) vs)
          | vnil => tt
          | vcons _ _ _ => refl

    def c-gmap-lane : evidence Π (- A : Type) → Π (- B : Type) →
        Π (n : Nat) → Π (i : Fin n) → Π (+ f : A → B) → Π (xs : Vec A n) →
        {vlookup B n i (gmap A B n f xs) ≡ f (vlookup A n i xs) : B} :=
      λ (- A : Type) → λ (- B : Type) → λ (n : Nat) → λ (i : Fin n) → λ (+ f : A → B) →
        match i motive (λ (k : Nat) → λ (j : Fin k) →
          Π (xs : Vec A k) →
          {vlookup B k j (gmap A B k f xs) ≡ f (vlookup A k j xs) : B})
          | fzero m => λ (xs : Vec A (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ z → {vhead B m (gmap A B (suc m) f z) ≡ f (vhead A m z) : B}) in
              refl
          | fsuc m j => λ (xs : Vec A (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ z → {vlookup B m j (vtail B m (gmap A B (suc m) f z)) ≡
                               f (vlookup A m j (vtail A m z)) : B}) in
              c-gmap-lane A B m j f (vtail A m xs)

    def batch-synth-policy-lane : evidence
        Π (n : Nat) → Π (phis : Vec U32 n) → Π (i : Fin n) →
        {vlookup U32 n i (batchSynthPolicyCode n phis) ≡
         evalPhasePolicyCodeW (vlookup U32 n i phis) synthPhasePolicyW : U32} :=
      λ (n : Nat) → λ (phis : Vec U32 n) → λ (i : Fin n) →
        c-gmap-lane U32 U32 n i (λ (phi : U32) → evalPhasePolicyCodeW phi synthPhasePolicyW) phis

    def batch-synth-rollout-lane : evidence
        Π (n : Nat) → Π (+ horizon : Nat) → Π (states : Vec HCStateW n) → Π (i : Fin n) →
        {vlookup RolloutOutW n i (batchSynthRollout n horizon states) ≡
         rolloutPhasePolicyW horizon (phaseRolloutInW (vlookup HCStateW n i states) synthPhasePolicyW wOne) : RolloutOutW} :=
      λ (n : Nat) → λ (+ horizon : Nat) → λ (states : Vec HCStateW n) → λ (i : Fin n) →
        c-gmap-lane HCStateW RolloutOutW n i
          (λ (s : HCStateW) → rolloutPhasePolicyW horizon (phaseRolloutInW s synthPhasePolicyW wOne))
          states
    """
  end

  defp render_feedback_policy_book(
         env_import,
         regen_line,
         search,
         best,
         st,
         p,
         joint_prog_terms,
         packed_u32s
       ) do
    r0 = best.cand.r0
    r1 = best.cand.r1

    phase_eq_types =
      Enum.map(0..(p - 1), fn phi ->
        "(Π (+ s : HCStateW) → {actionWToCode (evalPolicyProg #{phi} s synthPolicyProg) ≡ evalFeedbackPolicyCodeW (toU32 #{phi}) s synthFeedbackPolicyW : U32})"
      end)

    phase_eq_proofs =
      Enum.map(0..(p - 1), fn phi ->
        feedback_phase_proof(phi, r0, r1)
      end)

    phase_eq_ty = join_prod(phase_eq_types)
    phase_eq_val = join_term_pair(phase_eq_proofs)

    """
    -- Synthesized HalfCheetah-v5 Q40 PolicyProg book.
    -- Method: Muro-native GPU-batched CEGIS + CEGAR search over the Muro
    -- WGSL HalfCheetah environment (no outside simulator or RL library in the loop).
    --
    -- Found policy: #{render_program_summary(format_program_tag(best))}
    -- Search summary: #{st.candidates_evaluated} candidates, #{st.env_steps} GPU env steps, #{st.cegar_rounds} CEGAR rounds.
    -- Verified on #{search.verify_starts_count} perturbed starts x #{search.verify_full_horizon} steps (Muro Q40 model):
    --   upright=#{best.upright_count}/#{search.verify_starts_count}, mean_return=#{fmt_q40(best.mean_ret)}, min_return=#{fmt_q40(best.min_ret)}, max_abs_pitch=#{fmt_q40(best.max_pitch)}.
    -- Status: policy found by Muro search; global CSH-RL (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1) CoindHomo optimality is not yet proved.
    -- Zero axioms, zero holes.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.

    import "#{env_import}"

    -- ---------------------------------------------------------------------------
    -- 1. Phase-Clock + State-Feedback PolicyProg Representation and Evaluator
    -- ---------------------------------------------------------------------------

    data JointWaveProg : Type where
      jointWaveProg :
        Π (+ off : Nat) → Π (+ wid : Nat) →
        Π (+ lo : JointTorqueW) → Π (+ hi : JointTorqueW) → JointWaveProg

    data FeedbackRuleProg : Type where
      feedbackRuleProg :
        Π (+ dim0 : U32) → Π (+ w0 : I64) →
        Π (+ dim1 : U32) → Π (+ w1 : I64) →
        Π (+ thr : I128) →
        Π (+ phaseMask : U32) → Π (+ jointIdx : U32) →
        Π (+ overrideTorque : JointTorqueW) → FeedbackRuleProg

    data PolicyProg : Type where
      feedbackPolicyProg :
        Π (+ period : Nat) →
        Π (+ j0 : JointWaveProg) → Π (+ j1 : JointWaveProg) → Π (+ j2 : JointWaveProg) →
        Π (+ j3 : JointWaveProg) → Π (+ j4 : JointWaveProg) → Π (+ j5 : JointWaveProg) →
        Π (+ r0 : FeedbackRuleProg) → Π (+ r1 : FeedbackRuleProg) → PolicyProg

    def natLtW : run Π (+ a : Nat) → Π (+ b : Nat) → WBool :=
      λ (+ a : Nat) →
        match a motive (λ _ → Π (+ b : Nat) → WBool)
          | 0 => λ (+ b : Nat) →
              match b motive (λ _ → WBool) | 0 => wfalse | suc _ => wtrue
          | suc a1 => λ (+ b : Nat) →
              match b motive (λ _ → WBool) | 0 => wfalse | suc b1 => natLtW a1 b1

    def natSubW : run Π (+ a : Nat) → Π (+ b : Nat) → Nat :=
      λ (+ a : Nat) →
        match a motive (λ _ → Π (+ b : Nat) → Nat)
          | 0 => λ (+ _ : Nat) → 0
          | suc a1 => λ (+ b : Nat) →
              match b motive (λ _ → Nat) | 0 => suc a1 | suc b1 => natSubW a1 b1

    def evalJointWaveProg : run Π (+ phi : Nat) → Π (+ period : Nat) → Π (+ jw : JointWaveProg) → JointTorqueW :=
      λ (+ phi : Nat) → λ (+ period : Nat) → λ (+ jw : JointWaveProg) →
        match jw motive (λ _ → JointTorqueW)
          | jointWaveProg off wid lo hi =>
              (λ (+ sum : Nat) →
              (λ (+ r : Nat) →
                match (natLtW r wid) motive (λ _ → JointTorqueW)
                  | wtrue => lo
                  | wfalse => hi)
              (match (natLtW sum period) motive (λ _ → Nat)
                | wtrue => sum
                | wfalse => natSubW sum period))
              (plus phi off)

    def setJointActionW : run Π (+ a : ActionW) → Π (+ jointIdx : U32) → Π (+ val : JointTorqueW) → ActionW :=
      λ (+ a : ActionW) → λ (+ jointIdx : U32) → λ (+ val : JointTorqueW) →
        match a motive (λ _ → ActionW)
          | mkActW a0 a1 a2 a3 a4 a5 =>
              (match (eqi jointIdx (toU32 0)) motive (λ _ → ActionW)
                | wtrue => mkActW val a1 a2 a3 a4 a5
                | wfalse =>
                    (match (eqi jointIdx (toU32 1)) motive (λ _ → ActionW)
                      | wtrue => mkActW a0 val a2 a3 a4 a5
                      | wfalse =>
                          (match (eqi jointIdx (toU32 2)) motive (λ _ → ActionW)
                            | wtrue => mkActW a0 a1 val a3 a4 a5
                            | wfalse =>
                                (match (eqi jointIdx (toU32 3)) motive (λ _ → ActionW)
                                  | wtrue => mkActW a0 a1 a2 val a4 a5
                                  | wfalse =>
                                      (match (eqi jointIdx (toU32 4)) motive (λ _ → ActionW)
                                        | wtrue => mkActW a0 a1 a2 a3 val a5
                                        | wfalse =>
                                            (match (eqi jointIdx (toU32 5)) motive (λ _ → ActionW)
                                              | wtrue => mkActW a0 a1 a2 a3 a4 val
                                              | wfalse => mkActW a0 a1 a2 a3 a4 a5))))))

    def applyFeedbackRuleProg : run Π (+ a : ActionW) → Π (+ phi : U32) → Π (+ s : HCStateW) →
                                    Π (+ rule : FeedbackRuleProg) → ActionW :=
      λ (+ a : ActionW) → λ (+ phi : U32) → λ (+ s : HCStateW) → λ (+ rule : FeedbackRuleProg) →
        match rule motive (λ _ → ActionW)
          | feedbackRuleProg dim0 w0 dim1 w1 thr phaseMask jointIdx overrideTorque =>
              (match (lti jointIdx (toU32 6)) motive (λ _ → ActionW)
                | wtrue =>
                    (match (phaseBitActiveW phaseMask phi) motive (λ _ → ActionW)
                      | wtrue =>
                          (λ (+ lhs : I128) →
                            match (i128Lt lhs thr) motive (λ _ → ActionW)
                              | wtrue => setJointActionW a jointIdx overrideTorque
                              | wfalse => a)
                          (i128Add
                            (i128Mul (i128FromI64 w0) (hcStateDimW s dim0))
                            (i128Mul (i128FromI64 w1) (hcStateDimW s dim1)))
                      | wfalse => a)
                | wfalse => a)

    def evalPolicyPhase : run Π (+ phi : Nat) → Π (+ prog : PolicyProg) → ActionW :=
      λ (+ phi : Nat) → λ (+ prog : PolicyProg) →
        match prog motive (λ _ → ActionW)
          | feedbackPolicyProg period j0 j1 j2 j3 j4 j5 _ _ =>
              mkActW
                (evalJointWaveProg phi period j0)
                (evalJointWaveProg phi period j1)
                (evalJointWaveProg phi period j2)
                (evalJointWaveProg phi period j3)
                (evalJointWaveProg phi period j4)
                (evalJointWaveProg phi period j5)

    def evalPolicyProg : run Π (+ phi : Nat) → Π (+ s : HCStateW) → Π (+ prog : PolicyProg) → ActionW :=
      λ (+ phi : Nat) → λ (+ s : HCStateW) → λ (+ prog : PolicyProg) →
        match prog motive (λ _ → ActionW)
          | feedbackPolicyProg period j0 j1 j2 j3 j4 j5 r0 r1 =>
              applyFeedbackRuleProg
                (applyFeedbackRuleProg
                  (mkActW
                    (evalJointWaveProg phi period j0)
                    (evalJointWaveProg phi period j1)
                    (evalJointWaveProg phi period j2)
                    (evalJointWaveProg phi period j3)
                    (evalJointWaveProg phi period j4)
                    (evalJointWaveProg phi period j5))
                  (toU32 phi) s r0)
                (toU32 phi) s r1

    -- ---------------------------------------------------------------------------
    -- 2. Synthesized HalfCheetah PolicyProg and Packed GPU Policy
    -- ---------------------------------------------------------------------------

    def synthPolicyPeriod : run Nat := #{p}

    def synthFeedbackRuleProg0 : run FeedbackRuleProg :=
      feedbackRuleProg (toU32 #{r0.dim0}) (#{render_i64(r0.w0)}) (toU32 #{r0.dim1}) (#{render_i64(r0.w1)})
        (#{render_i128(r0.thr)}) (toU32 #{r0.phase_mask}) (toU32 #{r0.joint_idx}) #{code_to_torque_ctor(r0.override_code)}

    def synthFeedbackRuleProg1 : run FeedbackRuleProg :=
      feedbackRuleProg (toU32 #{r1.dim0}) (#{render_i64(r1.w0)}) (toU32 #{r1.dim1}) (#{render_i64(r1.w1)})
        (#{render_i128(r1.thr)}) (toU32 #{r1.phase_mask}) (toU32 #{r1.joint_idx}) #{code_to_torque_ctor(r1.override_code)}

    def synthPolicyProg : run PolicyProg :=
      feedbackPolicyProg #{p}
        (#{Enum.at(joint_prog_terms, 0)})
        (#{Enum.at(joint_prog_terms, 1)})
        (#{Enum.at(joint_prog_terms, 2)})
        (#{Enum.at(joint_prog_terms, 3)})
        (#{Enum.at(joint_prog_terms, 4)})
        (#{Enum.at(joint_prog_terms, 5)})
        synthFeedbackRuleProg0
        synthFeedbackRuleProg1

    def synthPhasePolicyW : run PhasePolicyW :=
      phasePolicyW (toU32 #{p})
        (#{Enum.at(packed_u32s, 0)}) (#{Enum.at(packed_u32s, 1)}) (#{Enum.at(packed_u32s, 2)})
        (#{Enum.at(packed_u32s, 3)}) (#{Enum.at(packed_u32s, 4)}) (#{Enum.at(packed_u32s, 5)})

    def synthFeedbackRule0 : run FeedbackRuleW :=
      feedbackRuleW (toU32 #{r0.dim0}) (#{render_i64(r0.w0)}) (toU32 #{r0.dim1}) (#{render_i64(r0.w1)})
        (#{render_i128(r0.thr)}) (toU32 #{r0.phase_mask}) (toU32 #{r0.joint_idx}) (toU32 #{r0.override_code})

    def synthFeedbackRule1 : run FeedbackRuleW :=
      feedbackRuleW (toU32 #{r1.dim0}) (#{render_i64(r1.w0)}) (toU32 #{r1.dim1}) (#{render_i64(r1.w1)})
        (#{render_i128(r1.thr)}) (toU32 #{r1.phase_mask}) (toU32 #{r1.joint_idx}) (toU32 #{r1.override_code})

    def synthFeedbackPolicyW : run FeedbackPolicyW :=
      feedbackPolicyW synthPhasePolicyW synthFeedbackRule0 synthFeedbackRule1

    def evalPolicyAt : run Π (+ phi : U32) → Π (+ s : HCStateW) → U32 :=
      λ (+ phi : U32) → λ (+ s : HCStateW) →
        evalFeedbackPolicyCodeW phi s synthFeedbackPolicyW

    def batchSynthRollout : run Π (- n : Nat) → Π (+ horizon : Nat) → Π (states : Vec HCStateW n) → Vec RolloutOutW n :=
      λ (- n : Nat) → λ (+ horizon : Nat) → λ (states : Vec HCStateW n) →
        gmap HCStateW RolloutOutW n
          (λ (s : HCStateW) →
            rolloutFeedbackPolicyW horizon (feedbackRolloutInW s synthFeedbackPolicyW wOne))
          states

    def batchSynthPolicyCode : run Π (- n : Nat) → Π (phis : Vec U32 n) → Π (states : Vec HCStateW n) → Vec U32 n :=
      λ (- n : Nat) → λ (phis : Vec U32 n) → λ (states : Vec HCStateW n) →
        gzip U32 HCStateW U32 n phis
          (λ (phi : U32) → λ (s : HCStateW) → evalFeedbackPolicyCodeW phi s synthFeedbackPolicyW)
          states

    -- ---------------------------------------------------------------------------
    -- 3. Checked Structural Agreement Evidence (Zero Axioms, Zero Holes)
    -- ---------------------------------------------------------------------------

    def synth-policy-period-eq : evidence {synthPolicyPeriod ≡ #{p} : Nat} := refl

    def fb-agree-1 : evidence
        Π (+ baseA : ActionW) → Π (+ baseC : U32) →
        Π (+ c : WBool) → Π (+ j : U32) → Π (+ t : JointTorqueW) →
        Π (eqTrue : {actionWToCode (setJointActionW baseA j t) ≡ setJointCodeW baseC j (torqueWToCode t) : U32}) →
        Π (eqFalse : {actionWToCode baseA ≡ baseC : U32}) →
        {actionWToCode (match c motive (λ _ → ActionW) | wtrue => setJointActionW baseA j t | wfalse => baseA)
         ≡ (match c motive (λ _ → U32) | wtrue => setJointCodeW baseC j (torqueWToCode t) | wfalse => baseC) : U32} :=
      λ (+ baseA : ActionW) → λ (+ baseC : U32) →
      λ (+ c : WBool) → λ (+ j : U32) → λ (+ t : JointTorqueW) →
      λ (eqTrue : {actionWToCode (setJointActionW baseA j t) ≡ setJointCodeW baseC j (torqueWToCode t) : U32}) →
      λ (eqFalse : {actionWToCode baseA ≡ baseC : U32}) →
        match c motive (λ b →
          {actionWToCode (match b motive (λ _ → ActionW) | wtrue => setJointActionW baseA j t | wfalse => baseA)
           ≡ (match b motive (λ _ → U32) | wtrue => setJointCodeW baseC j (torqueWToCode t) | wfalse => baseC) : U32})
          | wtrue => eqTrue
          | wfalse => eqFalse

    def fb-agree-2 : evidence
        Π (+ baseA : ActionW) → Π (+ baseC : U32) →
        Π (+ c0 : WBool) → Π (+ j0 : U32) → Π (+ t0 : JointTorqueW) →
        Π (+ c1 : WBool) → Π (+ j1 : U32) → Π (+ t1 : JointTorqueW) →
        Π (eqTT : {actionWToCode (setJointActionW (setJointActionW baseA j0 t0) j1 t1) ≡
                   setJointCodeW (setJointCodeW baseC j0 (torqueWToCode t0)) j1 (torqueWToCode t1) : U32}) →
        Π (eqTF : {actionWToCode (setJointActionW baseA j0 t0) ≡ setJointCodeW baseC j0 (torqueWToCode t0) : U32}) →
        Π (eqFT : {actionWToCode (setJointActionW baseA j1 t1) ≡ setJointCodeW baseC j1 (torqueWToCode t1) : U32}) →
        Π (eqFF : {actionWToCode baseA ≡ baseC : U32}) →
        {actionWToCode
           (match c1 motive (λ _ → ActionW)
             | wtrue => setJointActionW (match c0 motive (λ _ → ActionW) | wtrue => setJointActionW baseA j0 t0 | wfalse => baseA) j1 t1
             | wfalse => (match c0 motive (λ _ → ActionW) | wtrue => setJointActionW baseA j0 t0 | wfalse => baseA))
         ≡ (match c1 motive (λ _ → U32)
             | wtrue => setJointCodeW (match c0 motive (λ _ → U32) | wtrue => setJointCodeW baseC j0 (torqueWToCode t0) | wfalse => baseC) j1 (torqueWToCode t1)
             | wfalse => (match c0 motive (λ _ → U32) | wtrue => setJointCodeW baseC j0 (torqueWToCode t0) | wfalse => baseC)) : U32} :=
      λ (+ baseA : ActionW) → λ (+ baseC : U32) →
      λ (+ c0 : WBool) → λ (+ j0 : U32) → λ (+ t0 : JointTorqueW) →
      λ (+ c1 : WBool) → λ (+ j1 : U32) → λ (+ t1 : JointTorqueW) →
      λ (eqTT : {actionWToCode (setJointActionW (setJointActionW baseA j0 t0) j1 t1) ≡
                 setJointCodeW (setJointCodeW baseC j0 (torqueWToCode t0)) j1 (torqueWToCode t1) : U32}) →
      λ (eqTF : {actionWToCode (setJointActionW baseA j0 t0) ≡ setJointCodeW baseC j0 (torqueWToCode t0) : U32}) →
      λ (eqFT : {actionWToCode (setJointActionW baseA j1 t1) ≡ setJointCodeW baseC j1 (torqueWToCode t1) : U32}) →
      λ (eqFF : {actionWToCode baseA ≡ baseC : U32}) →
        match c0 motive (λ b0 →
          {actionWToCode
             (match c1 motive (λ _ → ActionW)
               | wtrue => setJointActionW (match b0 motive (λ _ → ActionW) | wtrue => setJointActionW baseA j0 t0 | wfalse => baseA) j1 t1
               | wfalse => (match b0 motive (λ _ → ActionW) | wtrue => setJointActionW baseA j0 t0 | wfalse => baseA))
           ≡ (match c1 motive (λ _ → U32)
               | wtrue => setJointCodeW (match b0 motive (λ _ → U32) | wtrue => setJointCodeW baseC j0 (torqueWToCode t0) | wfalse => baseC) j1 (torqueWToCode t1)
               | wfalse => (match b0 motive (λ _ → U32) | wtrue => setJointCodeW baseC j0 (torqueWToCode t0) | wfalse => baseC)) : U32})
          | wtrue => fb-agree-1 (setJointActionW baseA j0 t0) (setJointCodeW baseC j0 (torqueWToCode t0)) c1 j1 t1 eqTT eqTF
          | wfalse => fb-agree-1 baseA baseC c1 j1 t1 eqFT eqFF

    def synth-policy-agrees-gpu-all-phases : evidence
        #{phase_eq_ty} :=
      #{phase_eq_val}

    def c-vec-suc-eta : evidence Π (- A : Type) → Π (- m : Nat) → Π (xs : Vec A (suc m)) →
        {xs ≡ vcons m (vhead A m xs) (vtail A m xs) : Vec A (suc m)} :=
      λ (- A : Type) → λ (- m : Nat) → λ (xs : Vec A (suc m)) →
        match xs motive (λ (k : Nat) → λ (vs : Vec A k) →
          (match k motive (λ (q : Nat) → Vec A q → Type)
            | 0 => λ (_ : Vec A 0) → Unit
            | suc q => λ (vs1 : Vec A (suc q)) →
                {vs1 ≡ vcons q (vhead A q vs1) (vtail A q vs1) : Vec A (suc q)}) vs)
          | vnil => tt
          | vcons _ _ _ => refl

    def c-gmap-lane : evidence Π (- A : Type) → Π (- B : Type) →
        Π (n : Nat) → Π (i : Fin n) → Π (+ f : A → B) → Π (xs : Vec A n) →
        {vlookup B n i (gmap A B n f xs) ≡ f (vlookup A n i xs) : B} :=
      λ (- A : Type) → λ (- B : Type) → λ (n : Nat) → λ (i : Fin n) → λ (+ f : A → B) →
        match i motive (λ (k : Nat) → λ (j : Fin k) →
          Π (xs : Vec A k) →
          {vlookup B k j (gmap A B k f xs) ≡ f (vlookup A k j xs) : B})
          | fzero m => λ (xs : Vec A (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ z → {vhead B m (gmap A B (suc m) f z) ≡ f (vhead A m z) : B}) in
              refl
          | fsuc m j => λ (xs : Vec A (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ z → {vlookup B m j (vtail B m (gmap A B (suc m) f z)) ≡
                               f (vlookup A m j (vtail A m z)) : B}) in
              c-gmap-lane A B m j f (vtail A m xs)

    def c-gzip-lane : evidence Π (- A : Type) → Π (- B : Type) → Π (- C : Type) →
        Π (n : Nat) → Π (i : Fin n) → Π (+ f : A → B → C) → Π (xs : Vec A n) → Π (ys : Vec B n) →
        {vlookup C n i (gzip A B C n xs f ys) ≡ f (vlookup A n i xs) (vlookup B n i ys) : C} :=
      λ (- A : Type) → λ (- B : Type) → λ (- C : Type) → λ (n : Nat) → λ (i : Fin n) → λ (+ f : A → B → C) →
        match i motive (λ (k : Nat) → λ (j : Fin k) →
          Π (xs : Vec A k) → Π (ys : Vec B k) →
          {vlookup C k j (gzip A B C k xs f ys) ≡ f (vlookup A k j xs) (vlookup B k j ys) : C})
          | fzero m => λ (xs : Vec A (suc m)) → λ (ys : Vec B (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ zx → {vhead C m (gzip A B C (suc m) zx f ys) ≡ f (vhead A m zx) (vhead B m ys) : C}) in
              rewrite (c-vec-suc-eta B m ys)
                motive (λ zy → {vhead C m (gzip A B C (suc m) (vcons m (vhead A m xs) (vtail A m xs)) f zy) ≡ f (vhead A m xs) (vhead B m zy) : C}) in
              refl
          | fsuc m j => λ (xs : Vec A (suc m)) → λ (ys : Vec B (suc m)) →
              rewrite (c-vec-suc-eta A m xs)
                motive (λ zx → {vlookup C m j (vtail C m (gzip A B C (suc m) zx f ys)) ≡
                                f (vlookup A m j (vtail A m zx)) (vlookup B m j (vtail B m ys)) : C}) in
              rewrite (c-vec-suc-eta B m ys)
                motive (λ zy → {vlookup C m j (vtail C m (gzip A B C (suc m) (vcons m (vhead A m xs) (vtail A m xs)) f zy)) ≡
                                f (vlookup A m j (vtail A m xs)) (vlookup B m j (vtail B m zy)) : C}) in
              c-gzip-lane A B C m j f (vtail A m xs) (vtail B m ys)

    def batch-synth-policy-lane : evidence
        Π (n : Nat) → Π (phis : Vec U32 n) → Π (states : Vec HCStateW n) → Π (i : Fin n) →
        {vlookup U32 n i (batchSynthPolicyCode n phis states) ≡
         evalFeedbackPolicyCodeW (vlookup U32 n i phis) (vlookup HCStateW n i states) synthFeedbackPolicyW : U32} :=
      λ (n : Nat) → λ (phis : Vec U32 n) → λ (states : Vec HCStateW n) → λ (i : Fin n) →
        c-gzip-lane U32 HCStateW U32 n i
          (λ (phi : U32) → λ (s : HCStateW) → evalFeedbackPolicyCodeW phi s synthFeedbackPolicyW)
          phis states

    def batch-synth-rollout-lane : evidence
        Π (n : Nat) → Π (+ horizon : Nat) → Π (states : Vec HCStateW n) → Π (i : Fin n) →
        {vlookup RolloutOutW n i (batchSynthRollout n horizon states) ≡
         rolloutFeedbackPolicyW horizon (feedbackRolloutInW (vlookup HCStateW n i states) synthFeedbackPolicyW wOne) : RolloutOutW} :=
      λ (n : Nat) → λ (+ horizon : Nat) → λ (states : Vec HCStateW n) → λ (i : Fin n) →
        c-gmap-lane HCStateW RolloutOutW n i
          (λ (s : HCStateW) → rolloutFeedbackPolicyW horizon (feedbackRolloutInW s synthFeedbackPolicyW wOne))
          states
    """
  end

  defp rule_active_at?(r, phi) do
    r.joint_idx < 6 and Bitwise.band(Bitwise.bsr(r.phase_mask, phi), 1) == 1
  end

  defp feedback_cond_term(r) do
    "(i128Lt (i128Add (i128Mul (i128FromI64 (#{render_i64(r.w0)})) (hcStateDimW s (toU32 #{r.dim0}))) " <>
      "(i128Mul (i128FromI64 (#{render_i64(r.w1)})) (hcStateDimW s (toU32 #{r.dim1})))) (#{render_i128(r.thr)}))"
  end

  defp feedback_phase_proof(phi, r0, r1) do
    a0 = rule_active_at?(r0, phi)
    a1 = rule_active_at?(r1, phi)
    base_a = "(evalPolicyPhase #{phi} synthPolicyProg)"
    base_c = "(evalPhasePolicyCodeW (toU32 #{phi}) synthPhasePolicyW)"

    case {a0, a1} do
      {false, false} ->
        "(λ (+ s : HCStateW) → refl)"

      {true, false} ->
        "(λ (+ s : HCStateW) → fb-agree-1 #{base_a} #{base_c} #{feedback_cond_term(r0)} (toU32 #{r0.joint_idx}) #{code_to_torque_ctor(r0.override_code)} refl refl)"

      {false, true} ->
        "(λ (+ s : HCStateW) → fb-agree-1 #{base_a} #{base_c} #{feedback_cond_term(r1)} (toU32 #{r1.joint_idx}) #{code_to_torque_ctor(r1.override_code)} refl refl)"

      {true, true} ->
        "(λ (+ s : HCStateW) → fb-agree-2 #{base_a} #{base_c} #{feedback_cond_term(r0)} (toU32 #{r0.joint_idx}) #{code_to_torque_ctor(r0.override_code)} #{feedback_cond_term(r1)} (toU32 #{r1.joint_idx}) #{code_to_torque_ctor(r1.override_code)} refl refl refl refl)"
    end
  end

  defp rel_path(from_dir, to_file) do
    from = from_dir |> Path.expand() |> Path.split()
    to = to_file |> Path.expand() |> Path.split()
    {from, to} = drop_common_prefix(from, to)
    Path.join(List.duplicate("..", length(from)) ++ to)
  end

  defp drop_common_prefix([h | from], [h | to]), do: drop_common_prefix(from, to)
  defp drop_common_prefix(from, to), do: {from, to}

  defp torque_ctor(-1), do: "twNeg"
  defp torque_ctor(0), do: "twZero"
  defp torque_ctor(1), do: "twPos"

  defp code_to_torque_ctor(0), do: "twNeg"
  defp code_to_torque_ctor(1), do: "twZero"
  defp code_to_torque_ctor(2), do: "twPos"

  defp render_i64(v) when v >= 0, do: "toI64 #{v}"
  defp render_i64(v), do: "subi (toI64 0) (toI64 #{-v})"

  defp render_i128(v) when v >= 0 and v < 18_446_744_073_709_551_616, do: "qPos (toU64 #{v})"
  defp render_i128(v) when v < 0 and -v < 18_446_744_073_709_551_616, do: "qNeg (toU64 #{-v})"

  defp render_i128(v) do
    u = if v < 0, do: v + Bitwise.bsl(1, 128), else: v
    w0 = Bitwise.band(u, 0xFFFF_FFFF)
    w1 = Bitwise.band(Bitwise.bsr(u, 32), 0xFFFF_FFFF)
    w2 = Bitwise.band(Bitwise.bsr(u, 64), 0xFFFF_FFFF)
    w3 = Bitwise.band(Bitwise.bsr(u, 96), 0xFFFF_FFFF)
    "i128 (toU32 #{w0}) (toU32 #{w1}) (toU32 #{w2}) (toU32 #{w3})"
  end

  defp join_prod([single]), do: single
  defp join_prod([head | tail]), do: "#{head} ×\n    (#{join_prod(tail)})"

  defp join_refl_pair(1), do: "refl"
  defp join_refl_pair(n), do: "(refl, #{join_refl_pair(n - 1)})"

  defp join_term_pair([single]), do: single
  defp join_term_pair([head | tail]), do: "(#{head},\n     #{join_term_pair(tail)})"

  defp fmt_q40(v), do: :io_lib.format("~.3f", [v / @scale]) |> IO.iodata_to_binary()

  defp fmt_vx(final_x_q40, horizon) do
    :io_lib.format("~.3f", [final_x_q40 / @scale / (horizon * 0.05)]) |> IO.iodata_to_binary()
  end

  defp log(true, _msg), do: :ok
  defp log(false, msg), do: IO.puts(:stderr, msg)
end
