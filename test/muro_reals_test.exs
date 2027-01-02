defmodule Muro.RealsTest do
  use ExUnit.Case, async: false

  test "std:real-comp.muro checks with zero axiom dependencies" do
    assert Muro.check_file("lib/muro/std/real-comp.muro") == :ok
    assert Muro.Check.axiom_lines() == []
  end

  test "std:real-class.muro checks and reports classical axiom dependencies" do
    assert Muro.check_file("lib/muro/std/real-class.muro") == :ok
    lines = Muro.Check.axiom_lines()
    assert Enum.any?(lines, &String.starts_with?(&1, "irrational_power: depends on "))

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "irrational_power:") and &1 =~ "classical.LEM")
           )

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "irrational_power:") and &1 =~ "real-class.lub")
           )

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "csqrt2_sq:") and &1 =~ "real-class.lub")
           )

    refute Enum.any?(lines, &(&1 =~ "real-class.csqrt2_sq"))

    assert Enum.any?(lines, &(String.starts_with?(&1, "sub-agree:") and &1 =~ "real-class.embed"))

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "embedQReal:") and &1 =~ "real-class.embed")
           )
  end

  test "importing std:real-class.muro without mentioning classical entries stays silent" do
    dir = tmp()
    path = Path.join(dir, "silent_reals.muro")

    File.write!(path, """
    import "std:real-class.muro"

    def three : run Real := add (ofDyadic (dyadPos 2 0)) oneR
    """)

    assert Muro.check_file(path) == :ok
    assert Muro.Check.axiom_lines() == []
  end

  test "a run that reaches CReal, lub, embed, or IrrationalPower is refused by the wall" do
    dir = tmp()

    bad_body = Path.join(dir, "bad_body.muro")

    File.write!(bad_body, """
    import "std:real-class.muro"

    def leak : run CReal := czero
    """)

    assert {:error, msg_body} = Muro.check_file(bad_body)
    assert msg_body =~ "leak: a run depends on"
    assert msg_body =~ "real-class.CReal"

    bad_erased = Path.join(dir, "bad_erased.muro")

    File.write!(bad_erased, """
    import "std:real-class.muro"

    def leakErased : run Π (- h : IrrationalPower) → Real :=
      λ (- _ : IrrationalPower) → zeroR
    """)

    assert {:error, msg_erased} = Muro.check_file(bad_erased)
    assert msg_erased =~ "leakErased: a run depends on"
    assert msg_erased =~ "real-class.CReal"

    bad_embed = Path.join(dir, "bad_embed.muro")

    File.write!(bad_embed, """
    import "std:real-class.muro"

    def leakAgree : run Π (+ x : Real) →
        Π (- ag : EqCReal (embed (add x x)) (cadd (embed x) (embed x))) → Real :=
      λ (+ x : Real) →
      λ (- _ : EqCReal (embed (add x x)) (cadd (embed x) (embed x))) →
        add x x
    """)

    assert {:error, msg_embed} = Muro.check_file(bad_embed)
    assert msg_embed =~ "leakAgree: a run depends on"
    assert msg_embed =~ "real-class.embed"

    bad_lub = Path.join(dir, "bad_lub.muro")

    File.write!(bad_lub, """
    import "std:real-class.muro"

    def leakLub : run Π (- eq : EqCReal (lub Sqrt2Set sqrt2_inh sqrt2_bnd) csqrt2) → Real :=
      λ (- _ : EqCReal (lub Sqrt2Set sqrt2_inh sqrt2_bnd) csqrt2) → zeroR
    """)

    assert {:error, msg_lub} = Muro.check_file(bad_lub)
    assert msg_lub =~ "leakLub: a run depends on"
    assert msg_lub =~ "real-class.lub"
  end

  test "computable Real arithmetic, compare, sqrt, and QReal/QDyad quotients check and run" do
    dir = tmp()
    path = Path.join(dir, "comp_eval.muro")

    File.write!(path, """
    import "std:real-comp.muro"

    def halfR : run Real := ofDyadic (dHalf 1)
    def negThreeQuartersR : run Real := ofDyadic (dyadNeg 3 2)
    def twoComp : run Real := ofDyadic (dyadPos 2 0)

    def sumSelf : run Real := doubleReal halfR
    def prodSample : run Real := mul (ofDyadic (dyadPos 3 1)) (ofDyadic (dyadNeg 5 2))
    def nineQuartersR : run Real := ofDyadic (dyadPos 9 2)
    def rootNineQuarters : run Real :=
      sqrt nineQuartersR (ofDyadic-nonneg (dyadPos 9 2) tt)

    -- Non-constant varying Cauchy reals, including negative early approximants
    -- permitted by Nonneg.
    def rootTwoComp : run Real :=
      sqrt twoComp (ofDyadic-nonneg (dyadPos 2 0) tt)

    def rootZero : run Real :=
      sqrt zeroR (ofDyadic-nonneg dZero tt)

    def negZeroSeq : run Real :=
      mk (λ (+ n : Nat) → dNeg (dHalf n)) (λ (+ k : Nat) → k)

    def negZeroSeq-nonneg : evidence Nonneg negZeroSeq :=
      λ (k : Nat) → leDyad-refl (dNeg (dHalf k))

    def rootNegZero : run Real :=
      sqrt negZeroSeq negZeroSeq-nonneg

    def nearFourAt : run Π (+ n : Nat) → Dyadic :=
      λ (+ n : Nat) →
        match n motive (λ _ → Dyadic)
          | 0 => dyadNeg 1 1
          | suc m => dyadPos (plus (times 4 (pow2 (suc m))) 1) (suc m)

    def nearFourSeq : run Real :=
      mk nearFourAt (λ (+ k : Nat) → suc k)

    def nearFourSeq-nonneg : evidence Nonneg nearFourSeq :=
      λ (k : Nat) → leDyad-trans (dNeg (dHalf k)) dZero (nearFourAt (suc k)) tt tt

    def rootNearFour : run Real :=
      sqrt nearFourSeq nearFourSeq-nonneg

    def rootTwoSq : run Real := mul rootTwoComp rootTwoComp
    def rootTwoRoundTrip : run Real := sub (add rootTwoComp oneR) oneR
    def doubleRootTwo : run Real := doubleReal rootTwoComp
    def twoTimesRootTwo : run Real := mul twoComp rootTwoComp
    def nearFourTimesRootTwo : run Real := mul nearFourSeq rootTwoComp

    def cmpNegLt : run Near := compare (dHalf 2) negThreeQuartersR halfR
    def cmpPosGt : run Near := compare (dHalf 2) halfR negThreeQuartersR
    def cmpSelfClose : run Near := compare (dHalf 3) sumSelf oneR

    -- compare with eps <= 0: dZero, negative eps, and unnormalized zero/negative dyadic.
    def cmpZeroEps : run Near := compare dZero negThreeQuartersR halfR
    def cmpNegEps : run Near := compare (dyadNeg 1 2) negThreeQuartersR halfR
    def cmpUnnormZeroEps : run Near := compare (dyadic (mkInt 3 3) 2) negThreeQuartersR halfR
    def cmpUnnormNegEps : run Near := compare (dyadic (mkInt 2 5) 1) halfR negThreeQuartersR

    -- compare on non-constant varying Cauchy sequences (mul, sub, doubleReal, sqrt).
    def cmpRootTwoSqClose : run Near := compare (dHalf 4) rootTwoSq twoComp
    def cmpRootTwoSqLtThree : run Near := compare (dHalf 3) rootTwoSq (ofDyadic (dyadPos 3 0))
    def cmpRootTwoSqGtOne : run Near := compare (dHalf 3) rootTwoSq oneR
    def cmpSubRoundTrip : run Near := compare (dHalf 4) rootTwoRoundTrip rootTwoComp
    def cmpDoubleRootTwoClose : run Near := compare (dHalf 4) doubleRootTwo twoTimesRootTwo
    def cmpDoubleRootTwoGt : run Near := compare (dHalf 3) doubleRootTwo (ofDyadic (dyadPos 5 1))
    def cmpDoubleRootTwoLt : run Near := compare (dHalf 4) doubleRootTwo (ofDyadic (dyadPos 3 0))
    def cmpRootZeroClose : run Near := compare (dHalf 4) rootZero zeroR
    def cmpRootNegZeroClose : run Near := compare (dHalf 4) rootNegZero zeroR
    def cmpRootNearFourClose : run Near := compare (dHalf 3) rootNearFour twoComp
    def cmpRootNearFourGt : run Near := compare (dHalf 3) rootNearFour (ofDyadic (dyadPos 3 1))
    def cmpRootNearFourLt : run Near := compare (dHalf 3) rootNearFour (ofDyadic (dyadPos 5 1))
    def cmpVaryingProdClose : run Near :=
      compare (dHalf 3) nearFourTimesRootTwo (mul (ofDyadic (dyadPos 4 0)) rootTwoComp)

    -- Constructive walled quotient equations on QDyad and QReal (zero axioms).
    def qdyad-ring-check : evidence
        Π (a : QDyad) → Π (b : QDyad) →
        {qdAdd (qdAdd a (qdNeg a)) b ≡ b : (_ : I) → QDyad} :=
      λ (a : QDyad) → λ (b : QDyad) →
        transP QDyad
          (qdAdd (qdAdd a (qdNeg a)) b)
          (qdAdd qdZero b)
          b
          (congP QDyad QDyad (λ (z : QDyad) → qdAdd z b)
            (qdAdd a (qdNeg a)) qdZero
            (transP QDyad (qdAdd a (qdNeg a)) (qdAdd (qdNeg a) a) qdZero
              (qdAdd-comm a (qdNeg a))
              (qdAdd-neg-l a)))
          (qdAdd-zero-l b)

    -- Constructive Cauchy multiplication and commutative ring laws on QDyad and (Real, EqCauchy).
    def prodSample-cauchy : evidence Cauchy prodSample :=
      mul-cauchy
        (ofDyadic (dyadPos 3 1))
        (ofDyadic (dyadNeg 5 2))
        (ofDyadic-cauchy (dyadPos 3 1))
        (ofDyadic-cauchy (dyadNeg 5 2))

    def qdyad-mul-ring-check : evidence
        Π (a : QDyad) → Π (b : QDyad) → Π (c : QDyad) →
        {qdMul (qdMul a b) (qdAdd c qdZero) ≡ qdMul a (qdMul b c) : (_ : I) → QDyad} :=
      λ (a : QDyad) → λ (b : QDyad) → λ (c : QDyad) →
        transP QDyad
          (qdMul (qdMul a b) (qdAdd c qdZero))
          (qdMul (qdMul a b) c)
          (qdMul a (qdMul b c))
          (congP QDyad QDyad (qdMul (qdMul a b))
            (qdAdd c qdZero) c
            (transP QDyad (qdAdd c qdZero) (qdAdd qdZero c) c
              (qdAdd-comm c qdZero) (qdAdd-zero-l c)))
          (qdMul-assoc a b c)

    def qdyad-mul-dist-r-check : evidence
        Π (a : QDyad) → Π (b : QDyad) → Π (c : QDyad) →
        {qdMul (qdAdd a b) c ≡ qdAdd (qdMul a c) (qdMul b c) : (_ : I) → QDyad} :=
      qdMul-dist-r

    def real-eqCauchy-dist-check : evidence
        Π (+x : Real) → Π (+y : Real) → Π (+z : Real) →
        EqCauchy (canonMul x (canonAdd y z)) (canonAdd (canonMul x y) (canonMul x z)) :=
      canonMul-dist-l
    """)

    assert Muro.check_file(path) == :ok
    assert Muro.Check.axiom_lines() == []

    {:ok, src} = Muro.emit_file(path, Muro.RealsTest.CompEvalMod)
    [{mod, _}] = Code.compile_string(src)

    # doubleReal (1/2) == 1
    sum_self = apply(mod, :sumSelf, [])
    {:dyadic, {:mkInt, sp, sn}, se} = apply(mod, :approxAt, [sum_self, 3])
    assert sp - sn == Bitwise.bsl(1, se)

    # (3/2) * (-5/4) == -15/8
    prod = apply(mod, :prodSample, [])
    {:dyadic, {:mkInt, pp, pn}, pe} = apply(mod, :approxAt, [prod, 3])
    assert pe == 3
    assert pp - pn == -15

    # sqrt(9/4) == 3/2 exactly from index 1 onward
    root_nq = apply(mod, :rootNineQuarters, [])
    {:dyadic, {:mkInt, rp, rn}, re} = apply(mod, :approxAt, [root_nq, 2])
    assert (rp - rn) * 2 == 3 * Bitwise.bsl(1, re)

    assert apply(mod, :cmpNegLt, []) == :lt
    assert apply(mod, :cmpPosGt, []) == :gt
    assert apply(mod, :cmpSelfClose, []) == :close

    # compare with eps <= 0 always returns :close (including unnormalized zero)
    assert apply(mod, :cmpZeroEps, []) == :close
    assert apply(mod, :cmpNegEps, []) == :close
    assert apply(mod, :cmpUnnormZeroEps, []) == :close
    assert apply(mod, :cmpUnnormNegEps, []) == :close

    # Non-constant varying Cauchy reals: mul, sub, doubleReal, and compare
    root_two_sq = apply(mod, :rootTwoSq, [])
    {:dyadic, {:mkInt, qp, qn}, qe} = apply(mod, :approxAt, [root_two_sq, 2])
    assert abs(qp - qn - 2 * Bitwise.bsl(1, qe)) <= Bitwise.bsl(1, qe - 2)

    assert apply(mod, :cmpRootTwoSqClose, []) == :close
    assert apply(mod, :cmpRootTwoSqLtThree, []) == :lt
    assert apply(mod, :cmpRootTwoSqGtOne, []) == :gt
    assert apply(mod, :cmpSubRoundTrip, []) == :close
    assert apply(mod, :cmpDoubleRootTwoClose, []) == :close
    assert apply(mod, :cmpDoubleRootTwoGt, []) == :gt
    assert apply(mod, :cmpDoubleRootTwoLt, []) == :lt
    assert apply(mod, :cmpVaryingProdClose, []) == :close

    # sqrt on zeroR and on Nonneg sequences with negative samples, plus sqrt modulus
    root_zero = apply(mod, :rootZero, [])
    {:dyadic, {:mkInt, zp, zn}, _ze} = apply(mod, :approxAt, [root_zero, 2])
    assert zp - zn == 0
    assert apply(mod, :modOf, [root_zero, 2]) == 5
    assert apply(mod, :cmpRootZeroClose, []) == :close

    root_neg_zero = apply(mod, :rootNegZero, [])
    {:dyadic, {:mkInt, nzp, nzn}, _nze} = apply(mod, :approxAt, [root_neg_zero, 2])
    assert nzp - nzn == 0
    assert apply(mod, :modOf, [root_neg_zero, 0]) == 4
    assert apply(mod, :modOf, [root_neg_zero, 2]) == 8
    assert apply(mod, :cmpRootNegZeroClose, []) == :close

    near_four = apply(mod, :nearFourSeq, [])
    assert apply(mod, :seqOf, [near_four, 0]) == {:dyadic, {:mkInt, 0, 1}, 1}

    root_near_four = apply(mod, :rootNearFour, [])
    assert apply(mod, :modOf, [root_near_four, 0]) == 5
    assert apply(mod, :modOf, [root_near_four, 2]) == 9
    {:dyadic, {:mkInt, nfp, nfn}, nfe} = apply(mod, :approxAt, [root_near_four, 2])
    assert abs(nfp - nfn - 2 * Bitwise.bsl(1, nfe)) <= Bitwise.bsl(1, nfe - 2)
    assert apply(mod, :cmpRootNearFourClose, []) == :close
    assert apply(mod, :cmpRootNearFourGt, []) == :gt
    assert apply(mod, :cmpRootNearFourLt, []) == :lt
  end

  test "examples/real_hybrid.muro checks, reports classical evidence, and emits clean runs" do
    assert Muro.check_file("examples/real_hybrid.muro") == :ok
    lines = Muro.Check.axiom_lines()
    assert Enum.any?(lines, &String.starts_with?(&1, "twoPlusOne-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "double-oneR-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "qreal-neg-rootTwo-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "classical-irrational-power: depends on "))

    {:ok, src} = Muro.emit_file("examples/real_hybrid.muro", Muro.RealsTest.HybridEvalMod)
    refute src =~ "CReal"
    refute src =~ "LEM"
    refute src =~ "embed"
    refute src =~ "irrational_power"

    [{mod, _}] = Code.compile_string(src)
    assert apply(mod, :twoPlusOneAt2, []) == {:dyadic, {:mkInt, 3, 0}, 0}
    assert apply(mod, :bracketRootTwo, []) == {:lt, :gt}

    dir = tmp()
    tmp_path = Path.join(dir, "real_hybrid.muro")
    File.cp!("examples/real_hybrid.muro", tmp_path)

    for {backend, res} <- [
          {:python, Muro.emit_python(tmp_path)},
          {:js, Muro.emit_js(tmp_path)},
          {:lean, Muro.emit_lean(tmp_path)},
          {:haskell, Muro.emit_haskell(tmp_path)}
        ] do
      assert {:ok, [_ | _]} = res, "#{backend} failed on real_hybrid.muro: #{inspect(res)}"
    end

    for {backend, res, expected} <- [
          {:c, Muro.emit_c(tmp_path, nif: false), "c:lambda"},
          {:rust, Muro.emit_rust(tmp_path), "c:lambda"},
          {:zig, Muro.emit_zig(tmp_path), "c:lambda"},
          {:go, Muro.emit_go(tmp_path), "go: lambda"},
          {:v, Muro.emit_v(tmp_path), "v: lambda"},
          {:asm, Muro.emit_asm(tmp_path), "c:lambda"}
        ] do
      assert {:error, err} = res,
             "#{backend} unexpectedly accepted real_hybrid.muro: #{inspect(res)}"

      assert err =~ expected, "#{backend} returned unexpected refusal: #{inspect(err)}"
    end
  end

  test "existing interval and projection reals examples continue to check unchanged" do
    assert Muro.check_file("examples/real_proj.muro") == :ok
    assert Muro.Check.axiom_lines() == []
    assert Muro.check_file("examples/real_proj_nx.muro") == :ok
    assert Muro.check_file("examples/exact_reals.muro") == :ok
    assert Muro.Check.axiom_lines() == []
    assert Muro.check_file("examples/ramanujan.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    checker = "agda/_build/agree/Main"

    if File.exists?(checker) do
      assert {:ok, text} =
               Muro.Agree.run(
                 checker: checker,
                 paths: [
                   "lib/muro/std/real-comp.muro",
                   "lib/muro/std/real-class.muro",
                   "examples/real_hybrid.muro"
                 ],
                 allow: "scripts/agda-agree/allow.txt"
               )

      assert text =~ "accept lib/muro/std/real-comp.muro\n"
      assert text =~ "not-covered lib/muro/std/real-class.muro axiom\n"
      assert text =~ "not-covered examples/real_hybrid.muro axiom\n"
      assert text =~ "3 books: 1 accept, 0 refuse, 2 not-covered, 0 mismatch, 0 bad\n"
    end
  end

  defp tmp do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_reals_test_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    dir
  end
end
