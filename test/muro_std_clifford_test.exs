defmodule Muro.StdCliffordTest do
  use ExUnit.Case, async: true

  @wgsl_kernels ~w(
    bladeXorTable bladeNegTable
    cl3MulF32 cl3GradeInvF32 cl3RevF32 cl3AddF32 cl3ScaleF32 cl3MulU32
  )

  test "std:clifford.muro checks on disk with zero axioms and exports all required declarations" do
    assert {:ok, book} = Muro.Load.file("lib/muro/std/clifford.muro")
    assert Muro.Check.axiom_lines() == []
    names = Enum.map(book, & &1.name)

    for required <- ~w(
          Rat Vec3 Axis Blade MV MVRel MVQ ClExpr ClStep ClRel Cl3
          ratAdd ratSub ratMul ratNeg ratInv ratEqBool RatEq RatNonneg
          vecAdd vecNeg vecScale vecDot vecQuadForm vec3EqBool Vec3Eq
          bladeMask maskToBlade bladeGrade bladeXor bladeSwapCount bladeNeg bladeRevNeg
          bladeMask-roundtrip bladeSwapCount-parity bladeXor-assoc bladeNeg-cocycle
          mvZero mvOne mvE1 mvE2 mvE3 mvE12 mvE13 mvE23 mvE123 mvBasis mvAxis mvGet
          mvFromScalar mvScalarPart mvEmbedVec mvVectorPart
          mvAdd mvNeg mvSub mvScale mvMul mvGradeInv mvRev mvVecNormSq mvEqBool
          mvMul-basis mvMul-assoc mv-sq mvVecNormSq-eq-quadForm
          mvGradeInv-invol-run mvRev-invol-run
          mvqAdd mvqNeg mvqMul mvqIota mvqScal mvqGradeInv mvqRev mvqSq
          clIota clScal clAdd clMul clZero clOne clNeg clBasis clAxis
          clAdd-assoc clAdd-comm clAdd-zero-l clAdd-zero-r clAdd-neg-l clAdd-neg-r
          clMul-assoc clMul-one-l clMul-one-r clMul-zero-l clMul-zero-r
          clMul-dist-l clMul-dist-r clScal-eq clScal-add clScal-mul clScal-comm
          clIota-eq clIota-add clIota-scale clSq cl3IsSet cl3Ind
          cl3Rec cl3Rec-iota cl3Rec-scal cl3Rec-add cl3Rec-mul
          cl3Rec-unique cl3Rec-unique-funext Cl3HomSpec Cl3UniversalSpec cl3Universal
          cl3-univ-scal-to-units cl3-univ-pw-to-ext cl3-univ-ext-to-pw
          clToBlade bladeToCl clToBlade-bladeToCl bladeToCl-clToBlade
          clToBlade-bladeToCl-funext bladeToCl-clToBlade-funext
          clToBlade-inj bladeToCl-inj Cl3EquivSpec cl3Equiv cl3-equiv-retr-to-inj
          transportPredCl3ToMVQ transportPredMVQToCl3
          transportPredCl3ViaMVQ transportPredMVQViaCl3
          transportEqCl3ToMVQ transportEqMVQToCl3
          transportEq2Cl3ToMVQ transportEq2MVQToCl3
          cl3RunAddAgree cl3RunMulAgree cl3RunScaleAgree cl3RunIterMulAgree
          clGradeInv clGradeInv-iota clGradeInv-scal clGradeInv-add clGradeInv-mul clGradeInv-invol
          clToBlade-gradeInv mvqGradeInv-invol mvqGradeInv-add mvqGradeInv-mul
          Cl3GradeInvSpec cl3GradeInvSpec
          clRev clRev-iota clRev-scal clRev-add clRev-mul clRev-invol
          clToBlade-rev mvqRev-invol mvqRev-add mvqRev-mul
          Cl3RevSpec cl3RevSpec
          clPolarization clBasis-anticomm mvqPolarization mvqBasis-anticomm
          clVec-sq-norm clVec-rev-mul-norm clVec-gradeInv-mul-norm
          mvVecNormSq-nonneg mvVecNormSq-zero-to-vecZero vecZero-to-mvVecNormSq-zero
          mvVecNormSq-scale Cl3VecNormSpec cl3VecNormSpec cl3-norm-sq-to-rev
          CommRingOps CommRingLaws RQ RQCommRingSpec rqCommRingSpec
          RVec3 RVec3Eq DiagForm diagEuclid diagCl21 diagCl12 diagCl03 diagDeg201
          rvecBilin rvecQuadForm rbladeWeight rbladeWeight-cocycle
          RMV RMVEq rmvMul rmvMul-assoc rmv-sq RMVQ
          RClExpr RClStep RClRel RCl3 rcl3Rec RCl3HomSpec RCl3UniversalSpec rcl3Universal
          rcl3-univ-scal-to-units rcl3-univ-pw-to-ext rcl3-univ-ext-to-pw
          rclToBlade rbladeToCl rclToBlade-bladeToCl rbladeToCl-clToBlade
          RCl3EquivSpec rcl3Equiv rcl3-equiv-retr-to-inj
          RCl3GradeInvSpec rcl3GradeInvSpec RCl3RevSpec rcl3RevSpec
          RCl3VecNormSpec rcl3VecNormSpec rcl3-norm-sq-to-rev
          ratCommRingOps ratCommRingLaws
          RatQ ratqCommRingSpec clScalQ mvqScalQ
          RatQPathEq ratqPathCommRingOps ratqPathCommRingLaws ratqEuclidForm
          RatQCl3 ratqCl3Equiv ratqCl3GradeInvSpec ratqCl3RevSpec ratqCl3VecNormSpec
          RatDiag ratDiagCl30 ratDiagCl21 ratDiagCl12 ratDiagCl03 ratDiagDeg201
          mvMulDiag mvVecNormSqDiag Cl3Diag cl3DiagEquiv cl3DiagGradeInvSpec
          cl3DiagRevSpec cl3DiagVecNormSpec cl3DiagRunMulAgree
          check-e1-e2 check-e2-e1 check-e12-sq check-e123-sq
          check-cl21-e3-sq check-cl21-null-lightcone check-cl03-e1-sq check-deg201-e3-sq
        ) do
      assert required in names, "missing expected declaration #{required}"
    end
  end

  test "emitted Elixir erases quotient spec and evaluates all 64 basis products and algebra laws" do
    mod = Module.concat(Muro.StdCliffordEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("lib/muro/std/clifford.muro", mod)

    # All spec and evidence quotient/proof definitions erase cleanly.
    for erased <- ~w(
          cl3Rec clToBlade bladeToCl clGradeInv clRev mvqMul mvqSq clPolarization
          rcl3Rec rclToBlade rbladeToCl ratqAdd ratqMul ratqCl3Equiv cl3DiagEquiv
        ) do
      refute src =~ "def #{erased}", "erased symbol #{erased} leaked into Elixir emit"
    end

    [{^mod, _bin}] = Code.compile_string(src)

    blades = [:b0, :b1, :b2, :b3, :b4, :b5, :b6, :b7]

    # Exhaustively verify all 64 basis blade products against a XOR b and swap-count sign.
    for a <- blades, b <- blades do
      prod = apply(mod, :mvMul, [apply(mod, :mvBasis, [a]), apply(mod, :mvBasis, [b])])
      expected_idx = apply(mod, :bladeXor, [a, b])
      expected_neg = apply(mod, :bladeNeg, [a, b])
      expected = apply(mod, :mvSignedBasis, [expected_neg, expected_idx])
      assert apply(mod, :mvEqBool, [prod, expected]) == true, "mismatch on #{a} * #{b}"

      # Also cross-check bitmask arithmetic directly in Elixir.
      ia = apply(mod, :bladeMask, [a])
      ib = apply(mod, :bladeMask, [b])
      assert apply(mod, :bladeMask, [expected_idx]) == Bitwise.bxor(ia, ib)
      swaps = swap_count(ia, ib)
      assert apply(mod, :bladeSwapCount, [a, b]) == swaps
      assert expected_neg == (rem(swaps, 2) == 1)
    end

    # Rational vector squaring: (1/2 e1 + 1/3 e2 + 1/6 e3)^2 = (14/36)*1 = (7/18)*1.
    half = {:rat, 1, 0, 1}
    third = {:rat, 1, 0, 2}
    sixth = {:rat, 1, 0, 5}
    v = {:vec3, half, third, sixth}
    ev = apply(mod, :mvEmbedVec, [v])
    sq = apply(mod, :mvMul, [ev, ev])
    expected_q = apply(mod, :vecQuadForm, [v])
    assert apply(mod, :ratEqBool, [expected_q, {:rat, 7, 0, 17}]) == true
    assert apply(mod, :mvEqBool, [sq, apply(mod, :mvFromScalar, [expected_q])]) == true

    # Grade involution, reversion, and associativity on non-trivial rational multivectors
    # (all 8 blades non-zero, with halves, thirds, and quarters).
    m1 =
      {:mv, {:rat, 1, 0, 1}, {:rat, 0, 3, 1}, {:rat, 5, 0, 1}, {:rat, 1, 0, 1}, {:rat, 0, 1, 1},
       {:rat, 3, 0, 1}, {:rat, 0, 5, 1}, {:rat, 7, 0, 1}}

    m2 =
      {:mv, {:rat, 0, 1, 2}, {:rat, 2, 0, 2}, {:rat, 1, 0, 2}, {:rat, 0, 4, 2}, {:rat, 2, 0, 2},
       {:rat, 0, 1, 2}, {:rat, 5, 0, 2}, {:rat, 0, 2, 2}}

    m3 =
      {:mv, {:rat, 3, 0, 3}, {:rat, 0, 1, 3}, {:rat, 1, 0, 3}, {:rat, 3, 0, 3}, {:rat, 0, 5, 3},
       {:rat, 1, 0, 3}, {:rat, 0, 3, 3}, {:rat, 7, 0, 3}}

    lhs_assoc = apply(mod, :mvMul, [apply(mod, :mvMul, [m1, m2]), m3])
    rhs_assoc = apply(mod, :mvMul, [m1, apply(mod, :mvMul, [m2, m3])])
    assert apply(mod, :mvEqBool, [lhs_assoc, rhs_assoc]) == true

    # Reversion anti-automorphism: rev(m1 * m2) == rev(m2) * rev(m1)
    rev_prod = apply(mod, :mvRev, [apply(mod, :mvMul, [m1, m2])])
    prod_rev = apply(mod, :mvMul, [apply(mod, :mvRev, [m2]), apply(mod, :mvRev, [m1])])
    assert apply(mod, :mvEqBool, [rev_prod, prod_rev]) == true
    assert apply(mod, :mvRev, [apply(mod, :mvRev, [m1])]) == m1

    # Grade involution automorphism: alpha(m1 * m2) == alpha(m1) * alpha(m2)
    gi_prod = apply(mod, :mvGradeInv, [apply(mod, :mvMul, [m1, m2])])
    prod_gi = apply(mod, :mvMul, [apply(mod, :mvGradeInv, [m1]), apply(mod, :mvGradeInv, [m2])])
    assert apply(mod, :mvEqBool, [gi_prod, prod_gi]) == true
    assert apply(mod, :mvGradeInv, [apply(mod, :mvGradeInv, [m1])]) == m1

    # General rational diagonal signatures: Minkowski Cl(2,1), quaternion Cl(0,3), degenerate Cl(2,0,1).
    cl30 = apply(mod, :ratDiagCl30, [])
    cl21 = apply(mod, :ratDiagCl21, [])
    cl03 = apply(mod, :ratDiagCl03, [])
    deg201 = apply(mod, :ratDiagDeg201, [])

    e1 = apply(mod, :mvE1, [])
    e2 = apply(mod, :mvE2, [])
    e3 = apply(mod, :mvE3, [])
    one_mv = apply(mod, :mvOne, [])
    neg_one_mv = apply(mod, :mvNeg, [one_mv])
    zero_mv = apply(mod, :mvZero, [])

    assert apply(mod, :mvEqBool, [
             apply(mod, :mvMulDiag, [cl30, m1, m2]),
             apply(mod, :mvMul, [m1, m2])
           ]) ==
             true

    assert apply(mod, :mvEqBool, [apply(mod, :mvMulDiag, [cl21, e3, e3]), neg_one_mv]) == true

    null_vec = {:vec3, {:rat, 1, 0, 0}, {:rat, 0, 0, 0}, {:rat, 1, 0, 0}}

    assert apply(mod, :ratEqBool, [
             apply(mod, :mvVecNormSqDiag, [cl21, null_vec]),
             {:rat, 0, 0, 0}
           ]) == true

    assert apply(mod, :mvEqBool, [apply(mod, :mvMulDiag, [cl03, e1, e1]), neg_one_mv]) == true
    assert apply(mod, :mvEqBool, [apply(mod, :mvMulDiag, [cl03, e2, e2]), neg_one_mv]) == true
    assert apply(mod, :mvEqBool, [apply(mod, :mvMulDiag, [cl03, e3, e3]), neg_one_mv]) == true
    assert apply(mod, :mvEqBool, [apply(mod, :mvMulDiag, [deg201, e3, e3]), zero_mv]) == true
  end

  test "examples/clifford.muro checks with zero axioms and evaluates emitted Elixir" do
    mod = Module.concat(Muro.CliffordExampleEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("examples/clifford.muro", mod)
    assert Muro.Check.axiom_lines() == []
    refute src =~ "cl3RunMulAgree"
    [{^mod, _bin}] = Code.compile_string(src)
    assert apply(mod, :runCertifiedExample, []) == apply(mod, :mvE12, [])

    assert apply(mod, :cl3VecNormSqRun, [
             {:vec3, {:rat, 3, 0, 0}, {:rat, 4, 0, 0}, {:rat, 0, 0, 0}}
           ]) ==
             {:rat, 25, 0, 0}
  end

  test "examples/clifford.muro emits C" do
    copy = copy_clifford_example()
    assert {:ok, [h, c]} = Muro.emit_c(copy, nif: false)
    assert File.regular?(h) and File.regular?(c)
  end

  test "examples/clifford.muro emits Rust" do
    copy = copy_clifford_example()
    assert {:ok, [rs]} = Muro.emit_rust(copy)
    assert File.regular?(rs)
  end

  test "examples/clifford.muro emits Zig" do
    copy = copy_clifford_example()
    assert {:ok, [zig]} = Muro.emit_zig(copy)
    assert File.regular?(zig)
  end

  test "examples/clifford.muro emits Go" do
    copy = copy_clifford_example()
    assert {:ok, [go]} = Muro.emit_go(copy)
    assert File.regular?(go)
  end

  test "examples/clifford.muro emits Lean" do
    copy = copy_clifford_example()
    assert {:ok, [lean]} = Muro.emit_lean(copy)
    assert File.regular?(lean)
  end

  test "examples/clifford.muro emits Haskell" do
    copy = copy_clifford_example()
    assert {:ok, [hs]} = Muro.emit_haskell(copy)
    assert File.regular?(hs)
  end

  test "examples/clifford.muro emits JavaScript" do
    copy = copy_clifford_example()
    assert {:ok, _} = Muro.emit_js(copy)
  end

  test "examples/clifford.muro emits Python" do
    copy = copy_clifford_example()
    assert {:ok, _} = Muro.emit_python(copy)
  end

  test "examples/clifford_wgsl.muro checks with zero axioms and renders all 8 WGSL compute kernels" do
    assert {:ok, text} = Muro.emit_wgsl("examples/clifford_wgsl.muro")
    assert Muro.Check.axiom_lines() == []

    for name <- @wgsl_kernels do
      assert text =~ "// kernel #{name}\n", "missing WGSL kernel #{name}"
      refute text =~ "// refused #{name}:", "WGSL kernel #{name} was refused"
    end

    assert text =~ "array<u32>"
    assert text =~ "array<f32>"
    assert text =~ "bitcast<f32>(params.s_a0)"
    assert text =~ "bitcast<f32>(params.s_b7)"
    assert text =~ "select("
    refute text =~ "unsafe"
  end

  test "examples/clifford_wgsl.muro scaffolds a WGSL wgpu crate with all 8 kernels" do
    dir = tmp()
    assert {:ok, paths} = Muro.emit_wgsl("examples/clifford_wgsl.muro", out: dir)
    assert File.regular?(Path.join(dir, "Cargo.toml"))
    assert File.regular?(Path.join(dir, "src/lib.rs"))

    for name <- @wgsl_kernels do
      shader_path = Path.join([dir, "kernels", "#{name}.wgsl"])
      assert shader_path in paths
      assert File.regular?(shader_path)
    end
  end

  test "wall refusal: Cl3 cannot leak into run" do
    dir = tmp()

    wall = Path.join(dir, "clifford_wall.muro")

    File.write!(wall, """
    import "std:clifford.muro"
    def leak : run Cl3 := clOne
    """)

    assert {:error, msg} = Muro.check_file(wall)
    assert msg =~ "leak"
  end

  test "soundness refusal: e2*e1 != e12" do
    dir = tmp()

    wrong_sign = Path.join(dir, "clifford_wrong_sign.muro")

    File.write!(wrong_sign, """
    import "std:clifford.muro"
    def bad : evidence {mvMul mvE2 mvE1 ≡ mvE12 : MV} := refl
    """)

    assert {:error, msg} = Muro.check_file(wrong_sign)
    assert msg =~ "bad"
  end

  test "std:clifford-reals.muro checks on disk with zero axioms and exports setoid and quotient instances" do
    assert {:ok, book} = Muro.Load.file("lib/muro/std/clifford-reals.muro")
    assert Muro.Check.axiom_lines() == []
    names = Enum.map(book, & &1.name)

    for required <- ~w(
          dyadCommRingOps dyadCommRingLaws DyadicCl3 dyadCl3Equiv
          qdyadCommRingOps qdyadCommRingLaws QDyadCl3 qdyadCl3Equiv
          realCommRingOps realCommRingLaws RealQ realqCommRingSpec
          realQToQReal realQToQReal-cls realQToQReal-neg realQToQReal-add realQToQReal-mul-cauchy
          RealCauchyRingBridgeSpec realCauchyBridge-cls-to-units realCauchyRingBridge
          realqPathCommRingOps realqPathCommRingLaws RealQCl3 realqCl3Equiv
          RealVec3 RealDiag RealMV realDiagCl30 realDiagCl21 realDiagCl12 realDiagCl03 realDiagDeg201
          realMvMul realMvMulDiag realMvGradeInv realMvRev realMvVecNormSq realMvVecNormSqDiag
          RealVec3Cauchy RealDiagCauchy RealMVCauchy realMvMul-cauchy realMvMul-assoc-eqReal
          RealMVQ RealCl3 realCl3Rec RealCl3HomSpec RealCl3UniversalSpec realCl3Universal
          realCl3-univ-scal-to-units realCl3-univ-pw-to-ext realCl3-univ-ext-to-pw
          realClToBlade realBladeToCl RealCl3EquivSpec realCl3Equiv
          realCl3RunAddAgree realCl3RunScaleAgree realCl3RunMulAgree
          RealCl3GradeInvSpec realCl3GradeInvSpec RealCl3RevSpec realCl3RevSpec
          realClPolarization realClBasis-anticomm realMvqPolarization realMvqBasis-anticomm
          RealCl3VecNormSpec realCl3VecNormSpec realCl3-norm-sq-to-rev realCl3-norm-eqCauchy-to-eqReal
          RealCl3Diag realCl3DiagEquiv realCl3DiagGradeInvSpec realCl3DiagRevSpec
          realCl3DiagVecNormSpec realCl3DiagRunMulAgree
        ) do
      assert required in names, "missing expected std:clifford-reals.muro declaration #{required}"
    end
  end

  test "examples/clifford_reals.muro checks with zero axioms and evaluates emitted Elixir over computable Cauchy reals" do
    mod = Module.concat(Muro.CliffordRealsExampleEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("examples/clifford_reals.muro", mod)
    assert Muro.Check.axiom_lines() == []

    for erased <- ~w(
          realCl3Rec realClToBlade realBladeToCl canonReal canonAdd canonMul
          realQToQReal realCl3RunMulAgree realClPolarization
        ) do
      refute src =~ "def #{erased}", "erased symbol #{erased} leaked into Elixir emit"
    end

    [{^mod, _bin}] = Code.compile_string(src)

    # Certified quotient-tower e1 * e2 = e12 at blade b3.
    cert_e12 = apply(mod, :runCertifiedRealE12, [])
    {:dyadic, {:mkInt, cp, cn}, ce} = apply(mod, :realMvApproxBlade, [:b3, cert_e12, 2])
    assert cp - cn == Bitwise.bsl(1, ce)

    # Exhaustively verify all 64 basis blade products over computable Cauchy reals.
    blades = [:b0, :b1, :b2, :b3, :b4, :b5, :b6, :b7]

    for a <- blades, b <- blades do
      prod =
        apply(mod, :realMvMul, [
          apply(mod, :realMvBasis, [a]),
          apply(mod, :realMvBasis, [b])
        ])

      expected_idx = apply(mod, :bladeXor, [a, b])
      expected_neg = apply(mod, :bladeNeg, [a, b])

      for k <- blades do
        {:dyadic, {:mkInt, p, n}, e} = apply(mod, :realMvSeqBlade, [k, prod, 1])

        expected_num =
          cond do
            k != expected_idx -> 0
            expected_neg -> -Bitwise.bsl(1, e)
            true -> Bitwise.bsl(1, e)
          end

        assert p - n == expected_num, "real basis mismatch on (#{a} * #{b})[#{k}]"
      end
    end

    # Irrational sqrt(2) Euclidean Cl(3,0) vector squaring (sqrt(2) e1 + e2)^2 = 3
    # and Minkowski Cl(2,1) null lightcone vector (e1 + e2 + sqrt(2) e3)^2 = 0.
    assert apply(mod, :euclidRootTwoNearThree, []) == :close
    assert apply(mod, :euclidRootTwoBracket, []) == {:lt, :gt}
    assert apply(mod, :minkowskiNullNearZero, []) == :close
    assert apply(mod, :minkowskiNullBracket, []) == {:lt, :gt}

    # Quaternion signature Cl(0,3) over Real: e1^2 = e2^2 = e3^2 = -1.
    cl03 = apply(mod, :realDiagCl03, [])

    for axis_mv <- [:realMvE1, :realMvE2, :realMvE3] do
      sq =
        apply(mod, :realCl3DiagProduct, [cl03, apply(mod, axis_mv, []), apply(mod, axis_mv, [])])

      {:dyadic, {:mkInt, sp, sn}, se} = apply(mod, :realMvSeqBlade, [:b0, sq, 1])
      assert sp - sn == -Bitwise.bsl(1, se)
    end
  end

  test "examples/clifford_reals.muro emits Python" do
    copy = copy_clifford_reals_example()
    assert {:ok, _} = Muro.emit_python(copy)
  end

  test "examples/clifford_reals.muro emits JavaScript" do
    copy = copy_clifford_reals_example()
    assert {:ok, _} = Muro.emit_js(copy)
  end

  test "examples/clifford_reals.muro emits Lean" do
    copy = copy_clifford_reals_example()
    assert {:ok, [lean]} = Muro.emit_lean(copy)
    assert File.regular?(lean)
  end

  test "examples/clifford_reals.muro emits Haskell" do
    copy = copy_clifford_reals_example()
    assert {:ok, [hs]} = Muro.emit_haskell(copy)
    assert File.regular?(hs)
  end

  test "wall refusal: RealCl3 cannot leak into run" do
    dir = tmp()
    wall = Path.join(dir, "clifford_reals_wall.muro")

    File.write!(wall, """
    import "std:clifford-reals.muro"
    def leak : run RealCl3 := realClOne
    """)

    assert {:error, msg} = Muro.check_file(wall)
    assert msg =~ "leak"
  end

  defp swap_count(a, b) do
    a2 = Bitwise.band(Bitwise.bsr(a, 2), 1)
    a1 = Bitwise.band(Bitwise.bsr(a, 1), 1)
    b1 = Bitwise.band(Bitwise.bsr(b, 1), 1)
    b0 = Bitwise.band(b, 1)
    a2 * b1 + a2 * b0 + a1 * b0
  end

  defp copy_clifford_example do
    dir = tmp()
    copy = Path.join(dir, "clifford.muro")
    File.cp!("examples/clifford.muro", copy)
    copy
  end

  defp copy_clifford_reals_example do
    dir = tmp()
    copy = Path.join(dir, "clifford_reals.muro")
    File.cp!("examples/clifford_reals.muro", copy)
    copy
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_clifford_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
