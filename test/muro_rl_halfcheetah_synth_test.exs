defmodule Muro.RlHalfcheetahSynthTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  @orig_path "examples/rl_halfcheetah.muro"
  @gpu_path "examples/rl_halfcheetah_gpu.muro"
  @policy_path "examples/rl_halfcheetah_synth_policy.muro"
  @scale 1_099_511_627_776

  setup_all do
    {:ok, orig_src} = Muro.emit_file(@orig_path, Muro.RlHcSynthTestOrig)
    {:ok, pol_src} = Muro.emit_file(@policy_path, Muro.RlHcSynthTestPol)
    Code.compile_string(orig_src)
    Code.compile_string(pol_src)
    {:ok, orig: Muro.RlHcSynthTestOrig, pol: Muro.RlHcSynthTestPol}
  end

  test "synthesized policy book checks at default fuel with zero axioms and zero holes" do
    assert :ok = Muro.check_file(@policy_path)
    {:ok, closed} = Muro.Load.file(@policy_path, [])
    refute Enum.any?(closed, &(Map.get(&1, :kind) == :axiom))
    src = File.read!(@policy_path)
    refute src =~ ~r/\baxiom\b/
    refute src =~ ~r/:=\s*\?/
  end

  test "synth procedure routing detects the GPU HalfCheetah rollout interface" do
    {:ok, gpu_book} = Muro.Load.file(@gpu_path, [])
    assert Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(gpu_book)
    assert Muro.Synth.Numeric.Host.numeric_book?(gpu_book)

    assert {:ok, Muro.Synth.Procedure.Numeric} =
             Muro.Synth.Procedure.select(@gpu_path, Muro.Check.default_fuel())

    {:ok, orig_book} = Muro.Load.file(@orig_path, [])
    refute Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(orig_book)
  end

  test "short-horizon Muro rollout of synthesized policy is upright, fast, and bit-exact with rl_halfcheetah.muro",
       %{orig: orig, pol: pol} do
    assert pol.synthPolicyPeriod() == 4
    prog = pol.synthPolicyProg()
    packed = pol.synthPhasePolicyW()
    s0_wide = pol.initHCStateW()

    # PolicyProg and packed PhasePolicyW agree on all 4 phases
    for phi <- 0..3 do
      code_prog = pol.actionWToCode(pol.evalPolicyPhase(phi, prog))
      code_packed = pol.evalPhasePolicyCodeW(phi, packed)
      code_at = pol.evalPolicyAt(phi, s0_wide)
      assert code_prog == code_packed
      assert code_at == code_packed
    end

    # 100-step horizon from nominal reset: compare PolicyProg on rl_halfcheetah.muro
    # step-by-step against rl_halfcheetah_synth_policy.muro (both stepDiscreteCodeW and rolloutPhasePolicyW)
    horizon = 100

    {s_orig_end, s_wide_end, ret_sum_q40, max_pitch_q40} =
      Enum.reduce(0..(horizon - 1), {orig.initHCState(), s0_wide, 0, 0}, fn t,
                                                                            {so, sw, rsum, mp} ->
        phi = rem(t, 4)
        act_w = pol.evalPolicyPhase(phi, prog)
        code = pol.actionWToCode(act_w)
        act_o = act_w_to_orig(act_w)

        {so2, ro} = orig.stepDiscrete(so, act_o)
        {:hcStepOutW, sw2, rw} = pol.stepDiscreteCodeW(sw, code)

        {:hcState, qo, vo, to} = so2
        {:hcStateW, qw, vw, tw} = sw2
        assert orig_v9_ints(qo) == wide_v9_ints(qw)
        assert orig_v9_ints(vo) == wide_v9_ints(vw)
        assert to == tw
        ro_int = sint_to_int(ro)
        rw_int = i128_to_int(rw)
        assert ro_int == rw_int

        pitch_abs = abs(Enum.at(wide_v9_ints(qw), 2))
        {so2, sw2, rsum + rw_int, max(mp, pitch_abs)}
      end)

    assert elem(s_orig_end, 3) == horizon

    # Compare against rolloutPhasePolicyW on the same horizon
    {:rolloutOutW, s_roll, ret_roll, max_pitch_roll, first_fail} =
      pol.rolloutPhasePolicyW(horizon, {:phaseRolloutInW, s0_wide, packed, pol.wOne()})

    assert first_fail == 0
    assert s_roll == s_wide_end
    assert i128_to_int(ret_roll) == ret_sum_q40
    assert u128_to_int(max_pitch_roll) == max_pitch_q40

    ret_f = ret_sum_q40 / @scale
    {:hcStateW, q_end, _v_end, _t_end} = s_wide_end
    final_x_m = Enum.at(wide_v9_ints(q_end), 0) / @scale
    max_pitch_rad = max_pitch_q40 / @scale

    # Synthesized P4-muro-gpu achieves ~350 return and ~20m displacement in 100 steps with |pitch| < 0.25
    assert ret_f > 300.0, "expected 100-step Muro return > 300, got #{ret_f}"
    assert final_x_m > 16.0, "expected 100-step forward x > 16m, got #{final_x_m}"
    assert max_pitch_rad < 0.35, "expected max |pitch| < 0.35 rad, got #{max_pitch_rad}"
  end

  test "synthesized policy book emits WGSL kernels that validate with naga" do
    out_dir =
      Path.join(System.tmp_dir!(), "muro_hc_synth_pol_wgsl_#{System.unique_integer([:positive])}")

    File.rm_rf!(out_dir)
    on_exit(fn -> File.rm_rf!(out_dir) end)

    assert {:ok, _files} = Muro.emit_wgsl(@policy_path, out: out_dir)

    for kernel <- ~w(batchSynthPolicyCode batchSynthRollout) do
      wgsl = Path.join([out_dir, "kernels", "#{kernel}.wgsl"])
      assert File.exists?(wgsl)
      assert File.read!(wgsl) =~ "@compute @workgroup_size(64)"

      if naga = find_naga_validate() do
        {out, status} = System.cmd(naga, [wgsl], stderr_to_stdout: true)
        assert status == 0, "naga rejected #{kernel}.wgsl:\n#{out}"
      end
    end
  end

  test "gpu_rollout worker derives crate name from renamed book and builds with cargo check" do
    dir =
      Path.join(System.tmp_dir!(), "muro_hc_renamed_#{System.unique_integer([:positive])}")

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    wide_abs = Path.expand("examples/rl_halfcheetah_wide.muro")
    gpu_src = File.read!(@gpu_path)

    renamed_src =
      String.replace(gpu_src, ~s(import "rl_halfcheetah_wide.muro"), ~s(import "#{wide_abs}"))

    renamed_path = Path.join(dir, "other-hc-env.muro")
    File.write!(renamed_path, renamed_src)

    assert :ok = Muro.check_file(renamed_path)
    {:ok, renamed_book} = Muro.Load.file(renamed_path, [])
    assert Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(renamed_book)

    crate_name = renamed_path |> Path.basename(".muro") |> Muro.Emit.WgslHost.package_name()
    assert crate_name == "other_hc_env"

    work_dir = Path.join(dir, "crate")
    assert {:ok, _files} = Muro.emit_wgsl(renamed_path, out: work_dir)
    assert File.read!(Path.join(work_dir, "Cargo.toml")) =~ ~s(name = "other_hc_env")

    worker_src = Muro.Synth.Numeric.GpuRollout.worker_rust_src(crate_name)
    assert worker_src =~ "use other_hc_env::{"
    refute worker_src =~ "rl_halfcheetah_gpu"
    assert worker_src =~ "&rec[308..324]"

    bin_dir = Path.join(work_dir, "src/bin")
    File.mkdir_p!(bin_dir)
    File.write!(Path.join(bin_dir, "muro_hc_gpu_worker.rs"), worker_src)

    if System.find_executable("cargo") do
      target_dir = Path.join(System.tmp_dir!(), "muro_gpu_target")
      File.mkdir_p!(target_dir)
      env = [{"CARGO_TARGET_DIR", target_dir}]

      {out, status} =
        System.cmd("cargo", ["check", "--bin", "muro_hc_gpu_worker", "-j", "2"],
          cd: work_dir,
          env: env,
          stderr_to_stdout: true
        )

      assert status == 0, "cargo check on renamed worker failed:\n#{out}"
    end
  end

  test "worker readback preserves full 128-bit maxAbsPitch without 64-bit truncation" do
    big_pitch = Bitwise.bsl(1, 96) + Bitwise.bsl(7, 64) + 12_345
    neg_ret = -987_654_321_098_765_432_100
    neg_x = -42 * @scale

    bin =
      <<neg_ret::little-signed-128, big_pitch::little-unsigned-128, 17::little-unsigned-32,
        neg_x::little-signed-128, 50::little-unsigned-32>>

    assert [
             %{
               ret: ^neg_ret,
               max_pitch: ^big_pitch,
               first_fail: 17,
               final_x: ^neg_x,
               final_st: 50
             }
           ] = Muro.Synth.Numeric.GpuRollout.decode_worker_results(bin)
  end

  test "feedback winner PolicyProg includes override rules, checks symbolically at default fuel, and uses temp dir without touching cwd or anchor" do
    base_cand = %{
      period: 4,
      joints: {
        %{off: 0, wid: 2, lo: -1, hi: 1},
        %{off: 1, wid: 2, lo: 1, hi: -1},
        %{off: 0, wid: 3, lo: 1, hi: -1},
        %{off: 0, wid: 2, lo: 1, hi: -1},
        %{off: 0, wid: 2, lo: -1, hi: 1},
        %{off: 0, wid: 2, lo: 0, hi: -1}
      }
    }

    # r0 fires on phases 0,1,2,3 (mask 15) when pitch (dim 2) < 0 -> overrides j0 to +1 (code 2)
    # r1 fires on phases 0,2 (mask 5) when vx (dim 9) < 1.0 -> overrides j3 to -1 (code 0)
    # Across phi=0..3 this exercises both-active (phi=0,2) and r0-only (phi=1,3).
    r0 = %{
      dim0: 2,
      w0: 1,
      dim1: 0,
      w1: 0,
      thr: 0,
      phase_mask: 15,
      joint_idx: 0,
      override_code: 2
    }

    r1 = %{
      dim0: 9,
      w0: 1,
      dim1: 0,
      w1: 0,
      thr: @scale,
      phase_mask: 5,
      joint_idx: 3,
      override_code: 0
    }

    search = %{
      best: %{
        kind: :feedback,
        cand: %{base: base_cand, r0: r0, r1: r1},
        upright_count: 20,
        mean_ret: 4000 * @scale,
        min_ret: 3900 * @scale,
        max_pitch: div(@scale, 2),
        mean_final_x: 200 * @scale
      },
      cex_log: [],
      verify_starts_count: 20,
      verify_full_horizon: 1000,
      stats: %{
        candidates_evaluated: 100,
        env_steps: 20_000,
        dispatches: 5,
        gpu_ms: 50.0,
        elapsed_ms: 100,
        wall_steps_per_sec: 200_000.0,
        gpu_steps_per_sec: 400_000.0,
        cegar_rounds: 1
      }
    }

    anchor =
      Path.join(System.tmp_dir!(), "muro_hc_anchor_#{System.unique_integer([:positive])}")

    File.rm_rf!(anchor)
    File.mkdir_p!(anchor)
    on_exit(fn -> File.rm_rf!(anchor) end)

    cwd = File.cwd!()
    cwd_before = File.ls!(cwd) |> MapSet.new()
    seen_tmp = :ets.new(:seen_tmp, [:set, :private])

    checker = fn tmp_file, fuel ->
      :ets.insert(seen_tmp, {:path, tmp_file})
      # Must NOT create temp file inside cwd or anchor
      refute String.starts_with?(Path.expand(tmp_file), Path.expand(anchor) <> "/")
      refute Path.dirname(Path.expand(tmp_file)) == Path.expand(cwd)
      assert File.ls!(anchor) == []
      assert File.ls!(cwd) |> MapSet.new() == cwd_before
      Muro.check_file(tmp_file, fuel: fuel)
    end

    assert {:ok, res} =
             Muro.Synth.Numeric.GpuRollout.finalize_result(
               @gpu_path,
               anchor,
               nil,
               checker,
               Muro.Check.default_fuel(),
               search
             )

    [{:path, tmp_file}] = :ets.lookup(seen_tmp, :path)
    :ets.delete(seen_tmp)
    # Temp check directory was cleaned up reliably
    refute File.exists?(tmp_file)
    refute File.exists?(Path.dirname(tmp_file))
    assert File.ls!(anchor) == []

    book_src = res.book
    assert book_src =~ "data FeedbackRuleProg : Type where"
    assert book_src =~ "feedbackPolicyProg 4"
    assert book_src =~ "synthFeedbackRuleProg0"
    assert book_src =~ "synthFeedbackRuleProg1"
    assert book_src =~ "def evalPolicyProg :"
    assert book_src =~ "Π (+ s : HCStateW) → {actionWToCode (evalPolicyProg 0 s synthPolicyProg)"
    refute book_src =~ ~r/\baxiom\b/
    refute book_src =~ ~r/:=\s*\?/

    # Write to anchor (verifying relative import from anchor works) and emit Elixir + WGSL
    pol_file = Path.join(anchor, "fb_policy.muro")
    File.write!(pol_file, book_src)
    assert :ok = Muro.check_file(pol_file)

    fb_mod = Module.concat(Muro, "RlHcSynthTestFbPol#{System.unique_integer([:positive])}")
    {:ok, fb_ex_src} = Muro.emit_file(pol_file, fb_mod)
    Code.compile_string(fb_ex_src)

    prog = fb_mod.synthPolicyProg()
    packed_fb = fb_mod.synthFeedbackPolicyW()
    z = fb_mod.wZero()
    pos_hi = fb_mod.qPos(2 * @scale)
    neg_lo = fb_mod.qNeg(@scale)

    # 4 states exercising all 4 combinations of (r0 fires, r1 fires):
    # qpos[2] = pitch (dim 2), qvel[0] = vx (dim 9)
    mk_state = fn pitch, vx ->
      qpos = {:vec9W, z, z, pitch, z, z, z, z, z, z}
      qvel = {:vec9W, vx, z, z, z, z, z, z, z, z}
      {:hcStateW, qpos, qvel, 0}
    end

    s_neither = mk_state.(pos_hi, pos_hi)
    s_r0_only = mk_state.(neg_lo, pos_hi)
    s_r1_only = mk_state.(pos_hi, z)
    s_both = mk_state.(neg_lo, z)

    for phi <- 0..3, st <- [s_neither, s_r0_only, s_r1_only, s_both] do
      code_prog = fb_mod.actionWToCode(fb_mod.evalPolicyProg(phi, st, prog))
      code_gpu = fb_mod.evalFeedbackPolicyCodeW(phi, st, packed_fb)
      code_at = fb_mod.evalPolicyAt(phi, st)
      assert code_prog == code_gpu
      assert code_at == code_gpu
    end

    # Confirm the feedback overrides actually change the action relative to the base phase clock!
    base_phi0 = fb_mod.actionWToCode(fb_mod.evalPolicyPhase(0, prog))
    assert fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_neither, prog)) == base_phi0
    assert fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_r0_only, prog)) != base_phi0
    assert fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_r1_only, prog)) != base_phi0
    assert fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_both, prog)) != base_phi0

    assert fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_both, prog)) !=
             fb_mod.actionWToCode(fb_mod.evalPolicyProg(0, s_r0_only, prog))

    # WGSL shaders for feedback policy book validate with naga
    wgsl_dir = Path.join(anchor, "wgsl")
    assert {:ok, _} = Muro.emit_wgsl(pol_file, out: wgsl_dir)

    for kernel <- ~w(batchSynthPolicyCode batchSynthRollout) do
      wgsl = Path.join([wgsl_dir, "kernels", "#{kernel}.wgsl"])
      assert File.exists?(wgsl)

      if naga = find_naga_validate() do
        {out, status} = System.cmd(naga, [wgsl], stderr_to_stdout: true)
        assert status == 0, "naga rejected feedback #{kernel}.wgsl:\n#{out}"
      end
    end
  end

  test "gpu_rollout derives schema layout and byte offsets from the book, including reordered RolloutOutW" do
    {:ok, gpu_book} = Muro.Load.file(@gpu_path, [])

    assert {:ok, schema} = Muro.Synth.Numeric.GpuRollout.validate_schema(gpu_book)
    assert schema.num_qpos == 9
    assert schema.num_qvel == 9
    assert schema.state_dims == 18
    assert schema.num_joints == 6
    assert schema.state_words == 73
    assert schema.phase_in_words == 84
    assert schema.feedback_in_words == 110
    assert schema.rollout_out_words == 82
    assert schema.final_x_byte_off == 0
    assert schema.final_st_byte_off == 288
    assert schema.ret_byte_off == 292
    assert schema.max_pitch_byte_off == 308
    assert schema.first_fail_byte_off == 324

    # Reorder RolloutOutW fields: firstFailStep (4B), totalReturn (16B), maxAbsPitch (16B), finalState (292B)
    dir =
      Path.join(System.tmp_dir!(), "muro_hc_reordered_#{System.unique_integer([:positive])}")

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    wide_src = File.read!("examples/rl_halfcheetah_wide.muro")

    reordered_wide =
      wide_src
      |> String.replace(
        """
        data RolloutOutW : Type where
          rolloutOutW :
            Π (+finalState : HCStateW) →
            Π (+totalReturn : I128) →
            Π (+maxAbsPitch : U128) →
            Π (+firstFailStep : U32) → RolloutOutW

        def mkRolloutOutW : run Π (+fs : HCStateW) → Π (+tr : I128) → Π (+mp : U128) → Π (+ff : U32) → RolloutOutW :=
          λ (+fs : HCStateW) → λ (+tr : I128) → λ (+mp : U128) → λ (+ff : U32) → rolloutOutW fs tr mp ff
        """,
        """
        data RolloutOutW : Type where
          rolloutOutW :
            Π (+firstFailStep : U32) →
            Π (+totalReturn : I128) →
            Π (+maxAbsPitch : U128) →
            Π (+finalState : HCStateW) → RolloutOutW

        def mkRolloutOutW : run Π (+fs : HCStateW) → Π (+tr : I128) → Π (+mp : U128) → Π (+ff : U32) → RolloutOutW :=
          λ (+fs : HCStateW) → λ (+tr : I128) → λ (+mp : U128) → λ (+ff : U32) → rolloutOutW ff tr mp fs
        """
      )

    assert reordered_wide != wide_src
    wide_path = Path.join(dir, "reordered_wide.muro")
    File.write!(wide_path, reordered_wide)

    gpu_src =
      File.read!(@gpu_path)
      |> String.replace(~s(import "rl_halfcheetah_wide.muro"), ~s(import "reordered_wide.muro"))

    reordered_gpu_path = Path.join(dir, "reordered_gpu.muro")
    File.write!(reordered_gpu_path, gpu_src)

    assert :ok = Muro.check_file(reordered_gpu_path)
    {:ok, reordered_book} = Muro.Load.file(reordered_gpu_path, [])
    assert {:ok, rschema} = Muro.Synth.Numeric.GpuRollout.validate_schema(reordered_book)
    assert rschema.rollout_out_words == 82
    assert rschema.first_fail_byte_off == 0
    assert rschema.ret_byte_off == 4
    assert rschema.max_pitch_byte_off == 20
    assert rschema.final_x_byte_off == 36
    assert rschema.final_st_byte_off == 324

    crate_dir = Path.join(dir, "crate")
    assert {:ok, _} = Muro.emit_wgsl(reordered_gpu_path, out: crate_dir)
    crate_name = reordered_gpu_path |> Path.basename(".muro") |> Muro.Emit.WgslHost.package_name()
    worker_src = Muro.Synth.Numeric.GpuRollout.worker_rust_src(crate_name, rschema)
    assert worker_src =~ "&rec[4..20]"
    assert worker_src =~ "&rec[20..36]"
    assert worker_src =~ "&rec[0..4]"
    assert worker_src =~ "&rec[36..52]"
    assert worker_src =~ "&rec[324..328]"
    assert worker_src =~ "assert!(RolloutOutW::WORDS == 82);"

    bin_dir = Path.join(crate_dir, "src/bin")
    File.mkdir_p!(bin_dir)
    File.write!(Path.join(bin_dir, "muro_hc_gpu_worker.rs"), worker_src)

    cargo = System.find_executable("cargo")
    assert is_binary(cargo), "cargo executable not found"
    target_dir = Path.join(System.tmp_dir!(), "muro_gpu_target")
    File.mkdir_p!(target_dir)

    {out, status} =
      System.cmd(cargo, ["check", "--bin", "muro_hc_gpu_worker", "-j", "2"],
        cd: crate_dir,
        env: [{"CARGO_TARGET_DIR", target_dir}],
        stderr_to_stdout: true
      )

    assert status == 0, "cargo check on reordered worker failed:\n#{out}"
  end

  test "gpu_rollout refuses incompatible schemas with clear errors before WGSL emission" do
    dir =
      Path.join(System.tmp_dir!(), "muro_hc_bad_schema_#{System.unique_integer([:positive])}")

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    # 1. Partial GPU rollout book (missing required data defs)
    partial_path = Path.join(dir, "partial_gpu.muro")

    File.write!(partial_path, """
    import "std:gpu.muro"
    def batchRolloutPhaseHCW : run Π (- n : Nat) → Π (+ h : Nat) → Π (xs : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (+ h : Nat) → λ (xs : Vec U32 n) →
        gmap U32 U32 n (λ (x : U32) → x) xs
    """)

    assert :ok = Muro.check_file(partial_path)
    {:ok, partial_book} = Muro.Load.file(partial_path, [])
    assert Muro.Synth.Numeric.GpuRollout.gpu_rollout_book?(partial_book)

    assert {:error, msg} = Muro.Synth.Numeric.GpuRollout.validate_schema(partial_book)
    assert msg =~ "unsupported GPU rollout schema"
    assert msg =~ "missing required data definition"

    assert {:exit, 2, "", [cli_err]} =
             Muro.CLI.Synth.run([partial_path, "--on", "numeric"])

    assert cli_err =~ "unsupported GPU rollout schema"

    # Helper building a valid minimal 18D/6-joint schema book with customizable sections
    build_schema_book = fn opts ->
      qpos_type = Keyword.get(opts, :qpos_type, "Vec9W")
      phase_joints = Keyword.get(opts, :phase_joints, 6)
      act_joints = Keyword.get(opts, :act_joints, 6)
      out_extra = Keyword.get(opts, :out_extra, "")
      phase_sig = Keyword.get(opts, :phase_sig, :valid)

      phase_fields =
        Enum.map_join(0..(phase_joints - 1), " → ", fn j -> "Π (+j#{j} : U32)" end)

      act_fields =
        Enum.map_join(0..(act_joints - 1), " → ", fn j -> "Π (+tu#{j} : JointTorqueW)" end)

      phase_kernel =
        case phase_sig do
          :valid ->
            """
            def batchRolloutPhaseHCW : run Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec PhaseRolloutInW n) → Vec RolloutOutW n :=
              λ (-n : Nat) → λ (+horizon : Nat) → λ (inputs : Vec PhaseRolloutInW n) →
                gmap PhaseRolloutInW RolloutOutW n (λ (_ : PhaseRolloutInW) → dummyOut) inputs
            """

          :missing_horizon ->
            """
            def batchRolloutPhaseHCW : run Π (-n : Nat) → Π (inputs : Vec PhaseRolloutInW n) → Vec RolloutOutW n :=
              λ (-n : Nat) → λ (inputs : Vec PhaseRolloutInW n) →
                gmap PhaseRolloutInW RolloutOutW n (λ (_ : PhaseRolloutInW) → dummyOut) inputs
            """
        end

      out_arg = if out_extra == "", do: "", else: " (toU32 0)"

      """
      import "std:gpu.muro"
      import "std:wide.muro"

      data JointTorqueW : Type where
        twNeg  : JointTorqueW
        twZero : JointTorqueW
        twPos  : JointTorqueW

      data ActionW : Type where
        mkActW : #{act_fields} → ActionW

      data Vec6W : Type where
        vec6W :
          Π (+x0 : I128) → Π (+x1 : I128) → Π (+x2 : I128) →
          Π (+x3 : I128) → Π (+x4 : I128) → Π (+x5 : I128) → Vec6W

      data Vec9W : Type where
        vec9W :
          Π (+x0 : I128) → Π (+x1 : I128) → Π (+x2 : I128) →
          Π (+x3 : I128) → Π (+x4 : I128) → Π (+x5 : I128) →
          Π (+x6 : I128) → Π (+x7 : I128) → Π (+x8 : I128) → Vec9W

      data HCStateW : Type where
        hcStateW : Π (+qpos : #{qpos_type}) → Π (+qvel : #{qpos_type}) → Π (+st : U32) → HCStateW

      data PhasePolicyW : Type where
        phasePolicyW : Π (+period : U32) → #{phase_fields} → PhasePolicyW

      data FeedbackRuleW : Type where
        feedbackRuleW :
          Π (+dim0 : U32) → Π (+w0 : I64) →
          Π (+dim1 : U32) → Π (+w1 : I64) →
          Π (+thr : I128) →
          Π (+phaseMask : U32) → Π (+jointIdx : U32) → Π (+overrideCode : U32) → FeedbackRuleW

      data FeedbackPolicyW : Type where
        feedbackPolicyW :
          Π (+base : PhasePolicyW) →
          Π (+r0 : FeedbackRuleW) → Π (+r1 : FeedbackRuleW) → FeedbackPolicyW

      data PhaseRolloutInW : Type where
        phaseRolloutInW : Π (+s0 : HCStateW) → Π (+pol : PhasePolicyW) → Π (+pitchLimit : I128) → PhaseRolloutInW

      data FeedbackRolloutInW : Type where
        feedbackRolloutInW : Π (+s0 : HCStateW) → Π (+pol : FeedbackPolicyW) → Π (+pitchLimit : I128) → FeedbackRolloutInW

      data RolloutOutW : Type where
        rolloutOutW :
          Π (+finalState : HCStateW) →
          Π (+totalReturn : I128) →
          Π (+maxAbsPitch : U128) →
          Π (+firstFailStep : U32) → #{out_extra}RolloutOutW

      def z6 : run Vec6W := vec6W i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero
      def z9 : run Vec9W := vec9W i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero
      def initHCStateW : run HCStateW := hcStateW #{if qpos_type == "Vec6W", do: "z6 z6", else: "z9 z9"} (toU32 0)
      def stepDiscreteCodeW : run Π (+s : HCStateW) → Π (+c : U32) → HCStateW := λ (+s : HCStateW) → λ (+c : U32) → s
      def dummyOut : run RolloutOutW := rolloutOutW initHCStateW i128Zero u128Zero (toU32 0)#{out_arg}

      #{phase_kernel}

      def batchRolloutFeedbackHCW : run Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec FeedbackRolloutInW n) → Vec RolloutOutW n :=
        λ (-n : Nat) → λ (+horizon : Nat) → λ (inputs : Vec FeedbackRolloutInW n) →
          gmap FeedbackRolloutInW RolloutOutW n (λ (_ : FeedbackRolloutInW) → dummyOut) inputs
      """
    end

    # 2. Wrong joint count (4 joints instead of 6)
    four_joints_path = Path.join(dir, "four_joints.muro")
    File.write!(four_joints_path, build_schema_book.(phase_joints: 4, act_joints: 4))
    assert :ok = Muro.check_file(four_joints_path)

    assert {:error, :usage, err4} = Muro.Synth.Numeric.GpuRollout.run(four_joints_path)
    assert err4 =~ "PhasePolicyW has 4 joint field(s); expected 6"

    # 3. Wrong state dimensionality (12D instead of 18D)
    twelve_d_path = Path.join(dir, "twelve_d.muro")
    File.write!(twelve_d_path, build_schema_book.(qpos_type: "Vec6W"))
    assert :ok = Muro.check_file(twelve_d_path)

    assert {:error, :usage, err12} = Muro.Synth.Numeric.GpuRollout.run(twelve_d_path)
    assert err12 =~ "HCStateW has 12D state (6 qpos + 6 qvel I128 fields); expected 18D"

    # 4. Incompatible RolloutOutW layout (extra U32 field)
    bad_out_path = Path.join(dir, "bad_out.muro")
    File.write!(bad_out_path, build_schema_book.(out_extra: "Π (+extra : U32) → "))
    assert :ok = Muro.check_file(bad_out_path)

    assert {:error, :usage, err_out} = Muro.Synth.Numeric.GpuRollout.run(bad_out_path)

    assert err_out =~
             "RolloutOutW must be a single-constructor struct with exactly four live fields"

    # 5. Incompatible kernel signature (missing horizon : Nat)
    bad_sig_path = Path.join(dir, "bad_sig.muro")
    File.write!(bad_sig_path, build_schema_book.(phase_sig: :missing_horizon))
    assert :ok = Muro.check_file(bad_sig_path)

    assert {:error, :usage, err_sig} = Muro.Synth.Numeric.GpuRollout.run(bad_sig_path)
    assert err_sig =~ "batchRolloutPhaseHCW must have type"
  end

  test "gpu_rollout forwards --fuel to Muro.emit_wgsl/2 and accepts graded erased binders in kernel signatures" do
    dir =
      Path.join(System.tmp_dir!(), "muro_hc_fuel_#{System.unique_integer([:positive])}")

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    src = """
    import "std:gpu.muro"
    import "std:wide.muro"

    data JointTorqueW : Type where
      twNeg  : JointTorqueW
      twZero : JointTorqueW
      twPos  : JointTorqueW

    data ActionW : Type where
      mkActW :
        Π (+tu0 : JointTorqueW) → Π (+tu1 : JointTorqueW) → Π (+tu2 : JointTorqueW) →
        Π (+tu3 : JointTorqueW) → Π (+tu4 : JointTorqueW) → Π (+tu5 : JointTorqueW) → ActionW

    data Vec6W : Type where
      vec6W :
        Π (+x0 : I128) → Π (+x1 : I128) → Π (+x2 : I128) →
        Π (+x3 : I128) → Π (+x4 : I128) → Π (+x5 : I128) → Vec6W

    data Vec9W : Type where
      vec9W :
        Π (+x0 : I128) → Π (+x1 : I128) → Π (+x2 : I128) →
        Π (+x3 : I128) → Π (+x4 : I128) → Π (+x5 : I128) →
        Π (+x6 : I128) → Π (+x7 : I128) → Π (+x8 : I128) → Vec9W

    data HCStateW : Type where
      hcStateW : Π (+qpos : Vec9W) → Π (+qvel : Vec9W) → Π (+st : U32) → HCStateW

    data PhasePolicyW : Type where
      phasePolicyW :
        Π (+period : U32) →
        Π (+j0 : U32) → Π (+j1 : U32) → Π (+j2 : U32) →
        Π (+j3 : U32) → Π (+j4 : U32) → Π (+j5 : U32) → PhasePolicyW

    data FeedbackRuleW : Type where
      feedbackRuleW :
        Π (+dim0 : U32) → Π (+w0 : I64) →
        Π (+dim1 : U32) → Π (+w1 : I64) →
        Π (+thr : I128) →
        Π (+phaseMask : U32) → Π (+jointIdx : U32) → Π (+overrideCode : U32) → FeedbackRuleW

    data FeedbackPolicyW : Type where
      feedbackPolicyW :
        Π (+base : PhasePolicyW) →
        Π (+r0 : FeedbackRuleW) → Π (+r1 : FeedbackRuleW) → FeedbackPolicyW

    data PhaseRolloutInW : Type where
      phaseRolloutInW : Π (+s0 : HCStateW) → Π (+pol : PhasePolicyW) → Π (+pitchLimit : I128) → PhaseRolloutInW

    data FeedbackRolloutInW : Type where
      feedbackRolloutInW : Π (+s0 : HCStateW) → Π (+pol : FeedbackPolicyW) → Π (+pitchLimit : I128) → FeedbackRolloutInW

    data RolloutOutW : Type where
      rolloutOutW :
        Π (+finalState : HCStateW) →
        Π (+totalReturn : I128) →
        Π (+maxAbsPitch : U128) →
        Π (+firstFailStep : U32) → RolloutOutW

    def z9 : run Vec9W := vec9W i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero i128Zero
    def initHCStateW : run HCStateW := hcStateW z9 z9 (toU32 0)
    def stepDiscreteCodeW : run Π (+s : HCStateW) → Π (+c : U32) → HCStateW := λ (+s : HCStateW) → λ (+c : U32) → s
    def dummyOut : run RolloutOutW := rolloutOutW initHCStateW i128Zero u128Zero (toU32 0)

    def burn : run Π (n : Nat) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => 0
          | suc k => burn k

    def burn-ok : evidence {burn 2500 ≡ 0 : Nat} := refl

    def batchRolloutPhaseHCW : run Π (ghost : (0, 0) Nat) → Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec PhaseRolloutInW n) → Vec RolloutOutW n :=
      λ (ghost : (0, 0) Nat) → λ (-n : Nat) → λ (+horizon : Nat) → λ (inputs : Vec PhaseRolloutInW n) →
        gmap PhaseRolloutInW RolloutOutW n (λ (_ : PhaseRolloutInW) → dummyOut) inputs

    def batchRolloutFeedbackHCW : run Π (-n : Nat) → Π (+horizon : Nat) → Π (inputs : Vec FeedbackRolloutInW n) → Vec RolloutOutW n :=
      λ (-n : Nat) → λ (+horizon : Nat) → λ (inputs : Vec FeedbackRolloutInW n) →
        gmap FeedbackRolloutInW RolloutOutW n (λ (_ : FeedbackRolloutInW) → dummyOut) inputs
    """

    fuel_path = Path.join(dir, "fuel_gpu.muro")
    File.write!(fuel_path, src)

    # Confirm the book genuinely requires fuel above the default (2000).
    assert {:error, default_err} = Muro.check_file(fuel_path)
    assert default_err =~ "out of fuel"
    assert :ok = Muro.check_file(fuel_path, fuel: 10_000)

    # Forwarding fuel: 10_000 lets Muro.emit_wgsl/2 succeed and reach worker startup.
    assert {:error, :usage, "stopped after emit"} =
             Muro.Synth.Numeric.GpuRollout.run(fuel_path,
               fuel: 10_000,
               quiet: true,
               worker_starter: fn work_dir, crate_name, _schema, _quiet ->
                 assert crate_name == "fuel_gpu"
                 assert File.exists?(Path.join(work_dir, "kernels/batchRolloutPhaseHCW.wgsl"))
                 assert File.exists?(Path.join(work_dir, "kernels/batchRolloutFeedbackHCW.wgsl"))
                 {:error, "stopped after emit"}
               end
             )

    # Even with a preloaded book, low fuel is forwarded to Muro.emit_wgsl/2 and fails cleanly.
    {:ok, preloaded_book} = Muro.Load.file(fuel_path, fuel: 10_000)

    assert {:error, :usage, low_err} =
             Muro.Synth.Numeric.GpuRollout.run(fuel_path,
               book: preloaded_book,
               fuel: 500,
               quiet: true,
               worker_starter: fn _work_dir, _crate_name, _schema, _quiet ->
                 flunk("worker_starter should not run when WGSL emission runs out of fuel")
               end
             )

    assert low_err =~ "WGSL emission failed:"
    assert low_err =~ "out of fuel"
  end

  defp sint_to_int({:sInt, :spos, n}), do: n
  defp sint_to_int({:sInt, :sneg, n}), do: -n

  defp i128_to_int({:i128, w0, w1, w2, w3}) do
    u = w0 + Bitwise.bsl(w1, 32) + Bitwise.bsl(w2, 64) + Bitwise.bsl(w3, 96)
    if u >= Bitwise.bsl(1, 127), do: u - Bitwise.bsl(1, 128), else: u
  end

  defp u128_to_int({:u128, w0, w1, w2, w3}) do
    w0 + Bitwise.bsl(w1, 32) + Bitwise.bsl(w2, 64) + Bitwise.bsl(w3, 96)
  end

  defp orig_v9_ints(v), do: v |> Tuple.to_list() |> tl() |> Enum.map(&sint_to_int/1)
  defp wide_v9_ints(v), do: v |> Tuple.to_list() |> tl() |> Enum.map(&i128_to_int/1)

  defp tw_to_orig(:twNeg), do: :tNeg
  defp tw_to_orig(:twZero), do: :tZero
  defp tw_to_orig(:twPos), do: :tPos

  defp act_w_to_orig({:mkActW, a0, a1, a2, a3, a4, a5}) do
    {:mkAct, tw_to_orig(a0), tw_to_orig(a1), tw_to_orig(a2), tw_to_orig(a3), tw_to_orig(a4),
     tw_to_orig(a5)}
  end

  defp find_naga_validate do
    cand = Path.join([System.tmp_dir!(), "muro_naga_target", "release", "naga_validate"])
    if File.exists?(cand), do: cand, else: nil
  end
end
