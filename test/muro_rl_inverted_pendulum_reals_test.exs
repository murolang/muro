defmodule Muro.RlInvertedPendulumRealsTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  @book "examples/rl_inverted_pendulum_reals.muro"

  @u32_kernels ~w(
    batchInitConst batchInitFpZero batchInitZeroU32
    batchPolThM2Thd batchPolBit0 batchPolM6XM2Thd batchPolBit1a batchPolBit1b
    batchPolBit1 batchPol8ThPThd batchPolBit2 batchPolCode01 batchPolCode
    batchActionForce batchForce16 batchDamp16Sub batchCent16 batchFpAdd
    batchRth batchRthCosP batchXAccNum batchRxCosP16 batchThAccNum
    batchApplyInvRatio batchStepDelta batchMidVel batchRailHit
    batchClampX batchClampXd batchNextStep batchPhysFailed batchNextDone
    batchOrDone batchRewardCodes batchRewards
    batchHealthyRewardCodes batchHealthyRewards
  )

  @f32_kernels ~w(
    batchF32ThM2Thd batchF32Bit0 batchF32XdM2Thd batchF32Bit1a
    batchF32Bit1b batchF32EightThPThd batchF32Bit2
  )

  @kernels @u32_kernels ++ @f32_kernels

  # Q11 fixed-point constants matching examples/rl_inverted_pendulum.muro.
  @scale 2048
  @p16_fp 193
  @pg_fp 30_248
  @j16_d0_fp 2742
  @p16_d0_fp 6446
  @p_d0_fp 403
  @m_d0_fp 4145
  @c_d1_fp 607
  @f_gain16_fp 12_800
  @damp16_fp 128
  @inv_6 341
  @tau 41

  # Rational Real Taylor2 constants matching Section 4 of examples/rl_inverted_pendulum_reals.muro.
  @p16_r 59 / 627
  @pg_r 2437 / 165
  @j16_d0_r 1063 / 794
  @p16_d0_r 2285 / 726
  @p_d0_r 299 / 1520
  @m_d0_r 423 / 209
  @c_d1_r 85 / 287
  @f_gain16_r 25 / 4
  @damp16_r 1 / 16
  @tau_r 1 / 50

  test "rl_inverted_pendulum_reals.muro checks with zero axioms or holes and proves all key theorems" do
    assert Muro.check_file(@book) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(@book))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- ~w(
          dist-add dist-sub abs-mul-bound dist-mul dist-sq dist-recip
          neumann-recip-err sin-poly-lipschitz cos-poly-lipschitz
          dist-l0 dist-l1a dist-l1b dist-l2
          leQR-lin3-mono eqQR-lin3-add eqQR-lin3-scale
          dist-lin3-tri dist-lin3-add dist-lin3-sub dist-lin3-mul
          powHalfQR-mul8 absle-scale8-s
          absle-l0-s absle-l1a-s absle-l1b-s absle-l2-s
          real-f32-policy-margin-l0-lt real-f32-policy-margin-l0-gt
          real-f32-policy-margin-l1a-lt real-f32-policy-margin-l1a-gt
          real-f32-policy-margin-l1b-lt real-f32-policy-margin-l1b-gt
          real-f32-policy-margin-l2-lt real-f32-policy-margin-l2-gt
          gzip-lane-f32-elim batch-policy-f32-lane
          sIntToQR-addS sIntToQR-subS sIntToQR-scaleNatS sIntToQR-mulPosS-err sIntToQR-halfS-err
          sIntToQR-l0Exact sIntToQR-l1aExact sIntToQR-l1bExact sIntToQR-l2Exact
          policyReal-origin-act0
          policy-margin-bit0-lt policy-margin-bit0-gt
          policy-margin-bit1a-lt policy-margin-bit1a-gt
          policy-margin-bit1b-lt policy-margin-bit1b-gt
          policy-margin-bit2-lt policy-margin-bit2-gt
          policy-margin-3bit policy-margin-q11-quant policy-margin-obs-3bit
          deadzone-b0-disagree deadzone-b1-disagree deadzone-b2-disagree deadzone-agree-origin
          err-const-p16 err-const-pg err-const-j16D0 err-const-p16D0
          err-const-pD0 err-const-mD0 err-const-cD1 err-const-fGain16
          err-const-damp16 err-const-inv6 err-const-tau err-const-thTh
          err-action-force err-action-force-endpoints clampForceExact-action
          cos-q11-poly-err sin-q11-poly-err sin-q11-err cos-q11-err
          denomRatio-real-ge-1 invRatio-real-bounds invRatio-neumann-err invRatio-q11-err
          opbox-rx16-bound opbox-rth-bound opbox-xAcc-bound opbox-thAcc-bound
          opbox-midXd-bound opbox-midThd-bound
          substepNxQ-step-bound no-rail-hit-of-interior ksX-substep-no-rail no-rail-hit-step-of-interior
          force16-q11-err damp16-q11-err cent16-q11-err rx16-q11-err rth-q11-err
          xAcc-q11-err thAcc-q11-err
          errSubstepIP-nonneg errStepIP-nonneg errAfter-nonneg
          substep-err-perturbed substep-err-same-state
          step-err-perturbed step-err-same-state
          multistep-tracking-step multistep-tracking-err
          batch-ip-reals-link
        ) do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing #{name} in #{@book}"
      assert body != nil
    end
  end

  test "WGSL emission produces 44 valid shaders (35 U32 + 2 F32 reward + 7 F32 policy) accepted by naga and omits all proofs" do
    out_dir = tmp("wgsl")
    assert {:ok, paths} = Muro.emit_wgsl(@book, out: out_dir)
    wgsl_files = Enum.filter(paths, &String.ends_with?(&1, ".wgsl"))

    assert wgsl_files |> Enum.map(&Path.basename/1) |> Enum.sort() ==
             Enum.sort(Enum.map(@kernels, &(&1 <> ".wgsl")))

    b0_src = File.read!(Path.join(out_dir, "kernels/batchF32Bit0.wgsl"))
    assert b0_src =~ "@workgroup_size(64)"
    assert b0_src =~ "var<storage, read>"
    assert b0_src =~ "var<storage, read_write> out: array<u32>;"
    # 5.0f = 0x40A00000, 0.0f = 0x00000000
    assert b0_src =~ "bitcast<f32>(0x40A00000u)"
    assert b0_src =~ "bitcast<f32>(0x00000000u)"

    e8_src = File.read!(Path.join(out_dir, "kernels/batchF32EightThPThd.wgsl"))
    # 8.0f = 0x41000000
    assert e8_src =~ "bitcast<f32>(0x41000000u)"

    lib_src = File.read!(Path.join(out_dir, "src/lib.rs"))

    for fn_name <- @kernels do
      assert lib_src =~ "pub fn #{fn_name}(", "missing #{fn_name} in src/lib.rs"
    end

    refute lib_src =~ "unsafe"

    # Confirm emitted WGSL crate omits every spec and evidence declaration.
    assert {:ok, book} = Muro.Load.file(@book)
    wgsl_basenames = MapSet.new(Enum.map(wgsl_files, &Path.basename(&1, ".wgsl")))

    for d <- book, d[:mode] in [:spec, :evidence] do
      refute MapSet.member?(wgsl_basenames, d.name),
             "spec/evidence #{d.name} emitted as WGSL kernel"

      refute lib_src =~ "pub fn #{d.name}(", "spec/evidence #{d.name} emitted in src/lib.rs"
    end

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

  test "IR evaluator runs batchPolicyF32, policyReal, and errAfter, and Real Taylor2 residuals stay inside proved bounds" do
    funs = eval_image(@book)

    # 1. Exact Synthex 3-bit F32 GPU policy pipeline across ties and all 8 actions 0..7.
    f32_cases = [
      # Origin and -0.0 ties -> 0
      {0.0, 0.0, 0.0, 0.0, 0},
      {-0.0, 0.0, -0.0, 0.0, 0},
      # L0 = -5*xd - 2*thd + th: tie at 0 -> bit0=0 (code 0); -0.001 -> bit0=1 (code 1)
      {0.0, 0.0, 0.2, -0.5, 0},
      {0.0, -0.001, 0.2, -0.5, 1},
      # L1a = -6*x - 2*thd + xd, L1b = -7*x - 2*thd + th: tie -> bit1=0 (code 5); < 0 -> bit1=1 (code 7)
      {0.1, 0.7, 0.6, 0.0, 5},
      {0.1, 0.69, 0.59, 0.0, 7},
      # L2 = -8*th - thd + x: tie -> bit2=0 (code 2); < 0 -> bit2=1 (code 6)
      {0.8, 0.1, 0.0, 0.0, 2},
      {0.79, 0.1, 0.0, 0.0, 6},
      # Cover remaining action codes (3, 4, 5, 6, 7):
      {0.5, 0.0, 0.0, 0.5, 3},
      {-0.5, 0.1, -0.5, 0.0, 4},
      {-0.5, 0.1, 0.5, 0.0, 5},
      {0.2, 0.05, -0.2, 0.1, 6},
      {0.5, 0.1, 0.5, 0.5, 7}
    ]

    xs_f = Enum.map(f32_cases, fn {x, _, _, _, _} -> f32_bits(x) end)
    ths_f = Enum.map(f32_cases, fn {_, th, _, _, _} -> f32_bits(th) end)
    xds_f = Enum.map(f32_cases, fn {_, _, xd, _, _} -> f32_bits(xd) end)
    thds_f = Enum.map(f32_cases, fn {_, _, _, thd, _} -> f32_bits(thd) end)
    exp_acts = Enum.map(f32_cases, fn {_, _, _, _, a} -> a end)

    assert eval_u32_vec(funs, "batchPolicyF32", [
             vec_f32(xs_f),
             vec_f32(ths_f),
             vec_f32(xds_f),
             vec_f32(thds_f)
           ]) == exp_acts

    # 2. Exact rational policyReal: origin tie -> act0, plus the 3 deadzone bit-flip witnesses.
    qr_zero = {:con, "QR", "qr", [{:nat, 0}, {:nat, 0}, {:nat, 0}]}
    qr_neg_eps = {:con, "QR", "qr", [{:nat, 0}, {:nat, 1}, {:nat, 4095}]}
    qr_pos_eps = {:con, "QR", "qr", [{:nat, 1}, {:nat, 0}, {:nat, 4095}]}

    assert {:ok, {:con, "Action", "act0", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_zero, qr_zero, qr_zero],
               fuel: 1_000_000
             )

    assert {:ok, {:con, "Action", "act1", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_neg_eps, qr_zero, qr_zero],
               fuel: 1_000_000
             )

    assert {:ok, {:con, "Action", "act2", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_pos_eps, qr_zero, qr_zero, qr_zero],
               fuel: 1_000_000
             )

    assert {:ok, {:con, "Action", "act4", []}} =
             Muro.IR.Eval.call(funs, "policyReal", [qr_zero, qr_pos_eps, qr_zero, qr_zero],
               fuel: 1_000_000
             )

    # 3. Computable multi-step error recurrence errAfter: t = 0 via IR.Eval, t = 1 and 2 via kernel.
    err_zero = {:con, "ErrVec", "errVec", [qr_zero, qr_zero, qr_zero, qr_zero]}

    assert {:ok, ^err_zero} =
             Muro.IR.Eval.call(funs, "errAfter", [{:nat, 0}, err_zero], fuel: 100_000)

    assert :ok =
             check("""
             def err1-x-check   : evidence LeQR (evX (errAfter 1 errZero))   (qrPos 1271 999999)  := tt
             def err1-th-check  : evidence LeQR (evTh (errAfter 1 errZero))  (qrPos 1409 999999)  := tt
             def err1-xd-check  : evidence LeQR (evXd (errAfter 1 errZero))  (qrPos 4144 999999)  := tt
             def err1-thd-check : evidence LeQR (evThd (errAfter 1 errZero)) (qrPos 11535 999999) := tt
             def err2-x-check   : evidence LeQR (evX (errAfter 2 errZero))   (qrPos 2755 999999)  := tt
             def err2-th-check  : evidence LeQR (evTh (errAfter 2 errZero))  (qrPos 3394 999999)  := tt
             def err2-xd-check  : evidence LeQR (evXd (errAfter 2 errZero))  (qrPos 9087 999999)  := tt
             def err2-thd-check : evidence LeQR (evThd (errAfter 2 errZero)) (qrPos 27945 999999) := tt
             """)

    # 4. Verify Section 4 rational constants in the Muro book match the test reference exactly.
    for {name, expected} <- [
          {"p16_R", @p16_r},
          {"pg_R", @pg_r},
          {"j16D0_R", @j16_d0_r},
          {"p16D0_R", @p16_d0_r},
          {"pD0_R", @p_d0_r},
          {"mD0_R", @m_d0_r},
          {"cD1_R", @c_d1_r},
          {"fGain16_R", @f_gain16_r},
          {"damp16_R", @damp16_r},
          {"tau_R", @tau_r}
        ] do
      assert {:ok, {:con, "QR", "qr", [{:nat, pos}, {:nat, neg}, {:nat, den}]}} =
               Muro.IR.Eval.call(funs, name, [], fuel: 100_000)

      assert abs((pos - neg) / (den + 1) - expected) < 1.0e-15,
             "Section 4 constant #{name} drifted from test reference"
    end

    # 5. Empirical cross-check: float64 Real Taylor2 vs Q11 1-substep and 1-step
    # residuals stay strictly inside the formally proved substep-err-same-state and
    # step-err-same-state bounds across interior OpBox states and all 8 actions.
    opbox_samples = [
      {0, 0, 0, 0},
      {20, 20, 20, 20},
      {-20, -20, -20, -20},
      {0, -1, 746, -1760},
      {0, 0, -731, 1758},
      {1024, 300, -4096, 4096},
      {-1024, -300, 4096, -4096},
      {512, 350, 6000, -5000}
    ]

    for {xi, thi, xdi, thdi} <- opbox_samples, a <- 0..7 do
      u_r = -3.0 + 6.0 * a / 7.0
      u_q = action_force_signed(a)

      {rx1, rth1, rxd1, rthd1} =
        ref_real_taylor2_substep({xi / @scale, thi / @scale, xdi / @scale, thdi / @scale}, u_r)

      {qx1, qth1, qxd1, qthd1} = ref_q11_substep_signed({xi, thi, xdi, thdi}, u_q)

      assert abs(rx1 - qx1 / @scale) <= 611 / 1_000_000
      assert abs(rth1 - qth1 / @scale) <= 644 / 1_000_000
      assert abs(rxd1 - qxd1 / @scale) <= 1988 / 1_000_000
      assert abs(rthd1 - qthd1 / @scale) <= 5258 / 1_000_000

      if abs(rth1) <= 0.2 and abs(qth1) <= 409 and abs(rxd1) <= 4.0 and abs(rthd1) <= 4.0 and
           abs(qxd1) <= 8192 and abs(qthd1) <= 8192 do
        {rx2, rth2, rxd2, rthd2} = ref_real_taylor2_substep({rx1, rth1, rxd1, rthd1}, u_r)
        {qx2, qth2, qxd2, qthd2} = ref_q11_substep_signed({qx1, qth1, qxd1, qthd1}, u_q)

        assert abs(rx2 - qx2 / @scale) <= 1271 / 1_000_000
        assert abs(rth2 - qth2 / @scale) <= 1409 / 1_000_000
        assert abs(rxd2 - qxd2 / @scale) <= 4144 / 1_000_000
        assert abs(rthd2 - qthd2 / @scale) <= 11_535 / 1_000_000
      end
    end

    # 6. Confirm 1-substep vs 2-substep interior rail boundary:
    # (1800, 0, 7000, 0) with act7 stays <= 2048 after substep 1 (1950),
    # then exceeds 2048 on substep 2 (2120); (1638, 0, 7000, 0) stays <= 2048 on both.
    {qx1_hi, qth1_hi, qxd1_hi, qthd1_hi} = ref_q11_substep_signed({1800, 0, 7000, 0}, 6144)
    assert abs(qx1_hi) <= 2048
    {qx2_hi, _, _, _} = ref_q11_substep_signed({qx1_hi, qth1_hi, qxd1_hi, qthd1_hi}, 6144)
    assert abs(qx2_hi) > 2048

    {qx1_safe, qth1_safe, qxd1_safe, qthd1_safe} =
      ref_q11_substep_signed({1638, 0, 7000, 0}, 6144)

    assert abs(qx1_safe) <= 2048

    {qx2_safe, _, _, _} =
      ref_q11_substep_signed({qx1_safe, qth1_safe, qxd1_safe, qthd1_safe}, 6144)

    assert abs(qx2_safe) <= 2048
  end

  test "wall enforcement: promoting EvSReal or OpBoxReal to run, and F32 identity, are refused" do
    assert {:error, msg} =
             check("""
             def badReal : run EvSReal := asSReal

             def badBox : run Π (s : RealState) → Π (_ : OpBoxReal s) → Nat :=
               λ (s : RealState) → λ (h : OpBoxReal s) → h

             def badF32Id : evidence Π (x : F32) → {x ≡ x : F32} :=
               λ (x : F32) → refl
             """)

    assert msg =~ "badReal"
    assert msg =~ "badBox"
    assert msg =~ "badF32Id"
    assert msg =~ "no promotion"
    assert msg =~ "F32"
  end

  defp action_force_signed(0), do: -6144
  defp action_force_signed(1), do: -4389
  defp action_force_signed(2), do: -2633
  defp action_force_signed(3), do: -878
  defp action_force_signed(4), do: 878
  defp action_force_signed(5), do: 2633
  defp action_force_signed(6), do: 4389
  defp action_force_signed(7), do: 6144

  defp ref_real_taylor2_substep({x, th, xd, thd}, u) do
    s = :math.sin(th)
    c = :math.cos(th)
    inv_r = 1.0 / (1.0 + @c_d1_r * (1.0 - c * c))
    rx16 = @f_gain16_r * u - @damp16_r * xd + @p16_r * thd * thd * s
    rth = @pg_r * s - thd
    xacc = (@j16_d0_r * rx16 - @p_d0_r * rth * c) * inv_r
    thacc = (@m_d0_r * rth - @p16_d0_r * rx16 * c) * inv_r
    dxd = @tau_r * xacc
    dthd = @tau_r * thacc
    {x + @tau_r * (xd + 0.5 * dxd), th + @tau_r * (thd + 0.5 * dthd), xd + dxd, thd + dthd}
  end

  defp ref_q11_substep_signed({x, th, xd, thd}, u) do
    ath = abs(th)
    athd = abs(thd)
    sgn_th = if th < 0, do: -1, else: 1
    th2 = div(ath * ath, @scale)
    th3 = div(th2 * ath, @scale)
    sin_m = max(0, ath - div(@inv_6 * th3, @scale))
    cos_m = max(0, @scale - div(th2, 2))
    c2 = div(cos_m * cos_m, @scale)
    inv_r = max(0, @scale - div(@c_d1_fp * max(0, @scale - c2), @scale))
    f16 = trunc_mul(u, @f_gain16_fp)
    damp16 = trunc_mul(xd, @damp16_fp)
    thd2 = div(athd * athd, @scale)
    cent16 = sgn_th * div(div(@p16_fp * thd2, @scale) * sin_m, @scale)
    rx16 = f16 - damp16 + cent16
    rth = sgn_th * div(@pg_fp * sin_m, @scale) - thd

    xacc =
      trunc_mul(trunc_mul(rx16, @j16_d0_fp) - trunc_mul(trunc_mul(rth, @p_d0_fp), cos_m), inv_r)

    thacc =
      trunc_mul(trunc_mul(rth, @m_d0_fp) - trunc_mul(trunc_mul(rx16, @p16_d0_fp), cos_m), inv_r)

    dxd = trunc_mul(xacc, @tau)
    dthd = trunc_mul(thacc, @tau)
    dx = trunc_mul(xd + trunc_half(dxd), @tau)
    dth = trunc_mul(thd + trunc_half(dthd), @tau)
    {x + dx, th + dth, xd + dxd, thd + dthd}
  end

  defp trunc_mul(v, pm) when v < 0, do: -div(-v * pm, @scale)
  defp trunc_mul(v, pm), do: div(v * pm, @scale)

  defp trunc_half(v) when v < 0, do: -div(-v, 2)
  defp trunc_half(v), do: div(v, 2)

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
    dir = Path.join(System.tmp_dir!(), "muro-ip-reals-#{System.unique_integer([:positive])}")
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
        "muro_rl_ip_reals_#{tag}_#{System.unique_integer([:positive])}"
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
