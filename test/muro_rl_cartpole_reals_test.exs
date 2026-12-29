defmodule Muro.RlCartpoleRealsTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @book "examples/rl_cartpole_reals.muro"

  @kernels ~w(
    batchInitConst batchInitFpZero batchInitZeroU32
    batchPolicy batchPolicyF32
    batchCentrifugal batchTemp batchThetaAcc batchPoleReaction batchXAcc
    batchStepDelta batchFpAdd batchNextStep batchPhysFailed batchNextDone
    batchOrDone batchRewardCodes batchRewards
  )

  # Q11 fixed-point constants matching examples/rl_cartpole.muro.
  @scale 2048
  @g_fp 20070
  @f_fp 20480
  @inv_m 1862
  @pml 102
  @pml_inv_m 93
  @tau 41
  @inv_d0 3297
  @c_d1 150
  @inv_6 341

  test "rl_cartpole_reals.muro checks with zero axioms or holes and proves all key theorems" do
    assert Muro.check_file(@book) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(@book))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- ~w(
          dist-add dist-sub dist-lincomb-2-1 abs-mul-bound dist-mul dist-sq dist-recip
          neumann-recip-err sin-poly-lipschitz cos-poly-lipschitz
          const-cauchy absle-add-s absle-sub-s absle-lincomb-2-1-s
          real-f32-policy-margin-lt real-f32-policy-margin-gt batch-policy-f32-lane
          sIntToQR-addS sIntToQR-subS sIntToQR-sigmaExact sIntToQR-mulPosS-err
          policyReal-tie-right policyReal-lt policyReal-ge
          policy-margin-lt policy-margin-gt policy-margin-q11-quant
          policy-margin-biased-u32-lt policy-margin-biased-u32-gt
          policy-margin-obs-lt policy-margin-obs-gt
          deadzone-disagree-neg deadzone-disagree-zero deadzone-agree-origin
          denom-algebraic-eq
          err-const-g err-const-invM err-const-pml err-const-pmlInvM
          err-const-F err-const-tau err-const-inv6 err-const-invD0 err-const-cD1
          sin-q11-err-pole cos-q11-err-pole invD-q11-err-pole
          sin-q11-err-valid cos-q11-err-valid invD-q11-err-valid
          cent-q11-err-pole temp-q11-err-pole thetaAcc-q11-err-pole xAcc-q11-err-pole
          step-err-perturbed-pole step-err-same-state-pole step-err-same-state-pole-full
          cent-q11-err-valid temp-q11-err-valid thetaAcc-q11-err-valid xAcc-q11-err-valid
          step-err-same-state-valid
          errStepPole-nonneg errAfter-nonneg
          multistep-tracking-step multistep-tracking-err
          real-policy-exact-satisfies-deadzone q11-policy-satisfies-deadzone
          real-pole-inv-thd-bound real-pole-inv-dthd-right real-pole-inv-dthd-left
          real-pole-inv-step real-pole-inv-step-witness real-pole-inv-forever
          real-pole-inv-no-angle-fail real-gym-reset-in-pole-inv
          closed-loop-pole-tube-forever batch-cartpole-reals-link
        ) do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@book}"
      assert body != nil
    end
  end

  test "WGSL emission produces 18 valid shaders (17 from #638 + batchPolicyF32) accepted by naga" do
    out_dir = tmp("wgsl")
    assert {:ok, paths} = Muro.emit_wgsl(@book, out: out_dir)
    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))

    assert wgsl_files |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@kernels, &(&1 <> ".wgsl")))

    f32_pol_src = File.read!(Path.join(out_dir, "kernels/batchPolicyF32.wgsl"))
    assert f32_pol_src =~ "@workgroup_size(64)"
    assert f32_pol_src =~ "var<storage, read> thetas: array<f32>;"
    assert f32_pol_src =~ "var<storage, read> thetadots: array<f32>;"
    assert f32_pol_src =~ "var<storage, read_write> out: array<u32>;"
    # 2.0f = 0x40000000, 0.0f = 0x00000000, select(1u, 0u, 2*th + thd < 0)
    assert f32_pol_src =~ "bitcast<f32>(0x40000000u)"
    assert f32_pol_src =~ "bitcast<f32>(0x00000000u)"
    assert f32_pol_src =~ "select(1u, 0u,"

    lib_src = File.read!(Path.join(out_dir, "src/lib.rs"))
    assert lib_src =~ "pub fn batchPolicyF32("
    refute lib_src =~ "unsafe"

    for file <- wgsl_files do
      src = File.read!(file)
      assert src =~ "@workgroup_size(64)"
      assert_valid_wgsl_idents!(src, file)
    end

    root = Path.expand("test/support/naga_validate")

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--locked", "--" | wgsl_files],
        cd: root,
        stderr_to_stdout: true
      )

    assert status == 0, out
  end

  test "IR evaluator runs batchPolicyF32, policyReal, and errAfter, and float64 CartPole-v1 residuals lie inside proved bounds" do
    funs = eval_image(@book)

    # 1. Exact Synthex F32 GPU kernel: 2*theta + theta_dot < 0 ? 0 : 1, tie at 0 -> 1.
    f32_cases = [
      {0.0, 0.0, 1},
      {-0.0, 0.0, 1},
      {0.05, -0.10, 1},
      {-0.05, 0.10, 1},
      {0.05, -0.1001, 0},
      {0.05, -0.0999, 1},
      {-0.18, 0.30, 0},
      {-0.18, 0.40, 1},
      {0.18, -0.40, 0},
      {0.18, -0.30, 1}
    ]

    ths_f = Enum.map(f32_cases, fn {th, _, _} -> f32_bits(th) end)
    thds_f = Enum.map(f32_cases, fn {_, thd, _} -> f32_bits(thd) end)
    exp_acts = Enum.map(f32_cases, fn {_, _, a} -> a end)

    assert eval_u32_vec(funs, "batchPolicyF32", [vec_f32(ths_f), vec_f32(thds_f)]) == exp_acts

    # 2. Exact rational policyReal: tie at 0 -> actRight, strictly negative -> actLeft.
    qr_zero = {:con, "QR", "qr", [{:nat, 0}, {:nat, 0}, {:nat, 0}]}
    qr_neg_eps = {:con, "QR", "qr", [{:nat, 0}, {:nat, 1}, {:nat, 8191}]}
    qr_pos_eps = {:con, "QR", "qr", [{:nat, 1}, {:nat, 0}, {:nat, 8191}]}

    assert {:ok, {:con, "Action", "actRight", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_zero], fuel: 1_000_000)

    assert {:ok, {:con, "Action", "actLeft", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_neg_eps], fuel: 1_000_000)

    assert {:ok, {:con, "Action", "actRight", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_pos_eps], fuel: 1_000_000)

    # 3. Computable multi-step error recurrence errAfter starting from errZero:
    # t = 0 via IR.Eval, and t = 1, 5 via Muro's O(1) nat_fast kernel evaluator.
    err_zero = {:con, "ErrVec", "errVec", [qr_zero, qr_zero, qr_zero, qr_zero]}

    assert {:ok, ^err_zero} =
             Muro.IR.Eval.call(funs, "errAfter", [{:nat, 0}, err_zero], fuel: 100_000)

    assert :ok =
             check("""
             def err1-th-check : evidence LeQR (evTh (errAfter 1 errZero)) (qrPos 503 999999) := tt
             def err1-thd-check : evidence LeQR (evThd (errAfter 1 errZero)) (qrPos 1642 999999) := tt
             def err1-xd-check : evidence LeQR (evXd (errAfter 1 errZero)) (qrPos 808 999999) := tt
             def err1-x-check : evidence LeQR (evX (errAfter 1 errZero)) (qrPos 5196 999999) := tt
             def err5-th-check : evidence LeQR (evTh (errAfter 5 errZero)) (qrPos 3 999) := tt
             def err5-thd-check : evidence LeQR (evThd (errAfter 5 errZero)) (qrPos 11 999) := tt
             """)

    # 4. Empirical cross-check: float64 CartPole-v1 vs Q11 stepExact 1-step residuals
    # stay strictly inside our proved PoleInv and ValidExactState bounds.
    pole_inv_samples = [
      {0, 0, 0, 0},
      {102, 102, 102, 102},
      {-102, -102, -102, -102},
      {2048, 8192, 380, -1510},
      {-2048, -8192, -380, 1510},
      {4915, 4096, 380, -10},
      {-4915, -4096, -380, 10}
    ]

    for {xi, xdi, thi, thdi} <- pole_inv_samples, a <- [0, 1] do
      {fx, fxd, fth, fthd} =
        ref_float64_step(xi / @scale, xdi / @scale, thi / @scale, thdi / @scale, a)

      {qx, qxd, qth, qthd} = ref_q11_step_signed(xi, xdi, thi, thdi, a)
      assert abs(fth - qth / @scale) <= 503 / 1_000_000
      assert abs(fthd - qthd / @scale) <= 1642 / 1_000_000
      assert abs(fxd - qxd / @scale) <= 808 / 1_000_000
      assert abs(fx - qx / @scale) <= 567 / 1_000_000
    end

    valid_samples = [
      {4915, 493_568, 429, 45_056},
      {-4915, -493_568, -429, -45_056},
      {0, 493_568, 429, -45_056},
      {0, -493_568, -429, 45_056}
    ]

    for {xi, xdi, thi, thdi} <- valid_samples, a <- [0, 1] do
      {fx, fxd, fth, fthd} =
        ref_float64_step(xi / @scale, xdi / @scale, thi / @scale, thdi / @scale, a)

      {qx, qxd, qth, qthd} = ref_q11_step_signed(xi, xdi, thi, thdi, a)
      assert abs(fth - qth / @scale) <= 918 / 1_000_000
      assert abs(fthd - qthd / @scale) <= 3060 / 1_000_000
      assert abs(fxd - qxd / @scale) <= 1600 / 1_000_000
      assert abs(fx - qx / @scale) <= 5196 / 1_000_000
    end
  end

  test "wall enforcement: promoting EvSReal or RealPoleInv to run, and F32 identity, are refused" do
    assert {:error, msg1} =
             check("""
             def badReal : run EvSReal := asSReal
             """)

    assert msg1 =~ "no promotion"

    assert {:error, msg2} =
             check("""
             def badInv : run Π (s : RealState) → Π (_ : RealPoleInv s) → Nat :=
               λ (s : RealState) → λ (h : RealPoleInv s) → h
             """)

    assert msg2 =~ "no promotion"

    assert {:error, msg3} =
             check("""
             def badF32Id : evidence Π (x : F32) → {x ≡ x : F32} :=
               λ (x : F32) → refl
             """)

    assert msg3 =~ "F32"
  end

  defp ref_float64_step(x, xd, th, thd, a) do
    force = if a == 1, do: 10.0, else: -10.0
    costheta = :math.cos(th)
    sintheta = :math.sin(th)
    temp = (force + 0.05 * thd * thd * sintheta) / 1.1

    thacc =
      (9.8 * sintheta - costheta * temp) / (0.5 * (4.0 / 3.0 - 0.1 * costheta * costheta / 1.1))

    xacc = temp - 0.05 * thacc * costheta / 1.1
    {x + 0.02 * xd, xd + 0.02 * xacc, th + 0.02 * thd, thd + 0.02 * thacc}
  end

  defp ref_q11_step_signed(x, xd, th, thd, a) do
    force = if a == 1, do: @f_fp, else: -@f_fp
    ath = abs(th)
    athd = abs(thd)
    sgn_th = if th < 0, do: -1, else: 1
    th2 = div(ath * ath, @scale)
    th3 = div(th2 * ath, @scale)
    sin_m = max(0, ath - div(@inv_6 * th3, @scale))
    cos_m = max(0, @scale - div(th2, 2))
    c2 = div(cos_m * cos_m, @scale)
    one_m_c2 = max(0, @scale - c2)
    inv_d = div(@inv_d0 * max(0, @scale - div(@c_d1 * one_m_c2, @scale)), @scale)
    thd2 = div(athd * athd, @scale)
    pml_thd2 = div(@pml * thd2, @scale)
    cent = sgn_th * div(pml_thd2 * sin_m, @scale)
    temp = trunc_mul(force + cent, @inv_m)
    gs = sgn_th * div(@g_fp * sin_m, @scale)
    ct = trunc_mul(temp, cos_m)
    thacc = trunc_mul(gs - ct, inv_d)
    react = trunc_mul(trunc_mul(thacc, @pml_inv_m), cos_m)
    xacc = temp - react

    {x + trunc_mul(xd, @tau), xd + trunc_mul(xacc, @tau), th + trunc_mul(thd, @tau),
     thd + trunc_mul(thacc, @tau)}
  end

  defp trunc_mul(v, pm) when v < 0, do: -div(-v * pm, @scale)
  defp trunc_mul(v, pm), do: div(v * pm, @scale)

  defp f32_bits(x) do
    <<bits::unsigned-32>> = <<x::float-32>>
    bits
  end

  defp eval_image(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs
  end

  defp eval_u32_vec(funs, name, args) do
    assert {:ok, value} = Muro.IR.Eval.call(funs, name, args, fuel: 8_000_000)
    flatten_u32(value)
  end

  defp vec_f32(words) do
    Enum.reduce(Enum.reverse(words), {:con, "Vec", "vnil", []}, fn w, tail ->
      {:con, "Vec", "vcons", [{:nat, vlen(tail)}, {:f32, w}, tail]}
    end)
  end

  defp vlen({:con, "Vec", "vnil", []}), do: 0
  defp vlen({:con, "Vec", "vcons", [{:nat, n}, _, _]}), do: n + 1

  defp flatten_u32({:con, "Vec", "vnil", []}), do: []

  defp flatten_u32({:con, "Vec", "vcons", [_, {:word, :u32, w}, tail]}),
    do: [w | flatten_u32(tail)]

  defp assert_valid_wgsl_idents!(src, file) do
    code =
      src
      |> String.split("\n")
      |> Enum.map_join("\n", fn line ->
        case String.split(line, "//", parts: 2) do
          [before, _] -> before
          [only] -> only
        end
      end)

    idents = Regex.scan(~r/\b[A-Za-z_][A-Za-z0-9_]*\b/, code) |> List.flatten()

    for id <- idents do
      refute id == "_", "invalid WGSL identifier _ in #{file}"
      refute String.starts_with?(id, "__"), "invalid WGSL identifier #{id} in #{file}"
    end
  end

  defp check(src) do
    dir = Path.join(System.tmp_dir!(), "muro-cp-reals-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    path = Path.join(dir, "case.muro")
    book = Path.expand(@book)
    File.write!(path, "import \"#{book}\"\n\n" <> src)
    Muro.check_file(path)
  end

  defp tmp(tag) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_rl_cartpole_reals_#{tag}_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp has_hole?({:hole, _}), do: true
  defp has_hole?(:hole), do: true
  defp has_hole?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&has_hole?/1)
  defp has_hole?(l) when is_list(l), do: Enum.any?(l, &has_hole?/1)
  defp has_hole?(m) when is_map(m), do: m |> Map.values() |> Enum.any?(&has_hole?/1)
  defp has_hole?(_), do: false
end
