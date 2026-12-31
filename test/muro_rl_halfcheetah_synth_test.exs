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
